#!/usr/bin/env python3
"""
Standalone exact rational Krawczyk / Banach-contraction verifier for the 193 regular
Nash equilibria of the 5-player binary normal-form game T_193.

Uses ONLY Python's standard library (fractions.Fraction, json) — ZERO floating-point
arithmetic, ZERO external solver trust!

For each of the 193 boxes Q = {x on face F : ||x - c||_inf <= r} with dyadic rational
center c (denominator 2^96) and radius r = 2^-48:
  1. Verifies strict interiority: r < c_i < 1 - r for every active player i in S.
  2. Computes exact f(c) = (Delta_i(c))_{i in S} and exact Jacobian Df(c), and its
     exact rational inverse B = Df(c)^{-1} via Gauss-Jordan elimination over Q.
  3. Bounds sup_{x in Q} ||I - B Df(x)||_inf <= q := r * max_{u in S} sum_{i in S} |B_{u,i}| * L_i,
     where L_i is the exact sum over ordered distinct pairs (a, b) in S of the maximum
     absolute corner value of d^2 Delta_i / (dx_a dx_b) on face F (multilinear interpolation!).
  4. Verifies exact rational contraction & self-map inequalities:
       q < 1   and   ||B f(c)||_inf + q * r < r.
     By the Banach fixed-point theorem, Q contains a unique zero x* of f, and Df(x*) is
     nonsingular (since ||I - B Df(x*)||_inf <= q < 1).
  5. For every fixed player j not in S (action v_j in {0, 1}), bounds
     sup_{x in Q} |Delta_j(x) - Delta_j(c)| <= r * M_j using exact corner maxima of first
     derivatives, and verifies strict best-response margin:
       (2*v_j - 1) * Delta_j(c) > r * M_j.
  6. Verifies pairwise disjointness of all 193 boxes (different faces or ||c - c'||_inf > 2*r).
  7. Computes the exact Harsanyi index sgn(det(-Df(c))) and checks that the sum over all
     193 equilibria equals +1.
"""
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

OTH = [[1, 2, 3, 4], [0, 2, 3, 4], [0, 1, 3, 4], [0, 1, 2, 4], [0, 1, 2, 3]]


def eval_delta(T, i, x):
    """Exact rational evaluation of multilinear payoff difference Delta_i(x)."""
    o = OTH[i]
    xs = [x[o[b]] for b in range(4)]
    tot = Fraction(0)
    for mask in range(16):
        w = Fraction(T[i][mask])
        for b in range(4):
            w *= xs[b] if ((mask >> (3 - b)) & 1) else (1 - xs[b])
        tot += w
    return tot


def eval_grad(T, i, x):
    """Exact rational gradient d Delta_i / d x_p at x."""
    o = OTH[i]
    xs = [x[o[b]] for b in range(4)]
    grad = [Fraction(0)] * 5
    for mask in range(16):
        c = Fraction(T[i][mask])
        bits = [(mask >> (3 - b)) & 1 for b in range(4)]
        factors = [xs[b] if bits[b] else (1 - xs[b]) for b in range(4)]
        for b in range(4):
            d_f = c * (1 if bits[b] else -1)
            for b2 in range(4):
                if b2 != b:
                    d_f *= factors[b2]
            grad[o[b]] += d_f
    return grad


def corner_max_d1(T, i, a, fixed_map):
    """
    Exact maximum of |d Delta_i / d x_a| over all corners of face defined by fixed_map.
    Since d Delta_i / d x_a is multilinear in the remaining free coordinates, its maximum
    over the face is attained at a corner of the face!
    """
    if a == i:
        return Fraction(0)
    o = OTH[i]
    pos_a = o.index(a)
    bit_a = 1 << (3 - pos_a)
    free_b = [b for b in range(4) if b != pos_a and o[b] not in fixed_map]
    base_mask = 0
    for b in range(4):
        if o[b] in fixed_map and fixed_map[o[b]] == 1:
            base_mask |= (1 << (3 - b))
    mx = 0
    for sub in range(1 << len(free_b)):
        m0 = base_mask
        for idx, b in enumerate(free_b):
            if (sub >> idx) & 1:
                m0 |= (1 << (3 - b))
        m1 = m0 | bit_a
        val = abs(T[i][m1] - T[i][m0])
        if val > mx:
            mx = val
    return Fraction(mx)


def corner_max_d2(T, i, a, b, fixed_map):
    """
    Exact maximum of |d^2 Delta_i / (d x_a d x_b)| over all corners of face defined by fixed_map.
    """
    if a == b or a == i or b == i:
        return Fraction(0)
    o = OTH[i]
    pa = o.index(a)
    pb = o.index(b)
    ba = 1 << (3 - pa)
    bb = 1 << (3 - pb)
    free_b = [r for r in range(4) if r != pa and r != pb and o[r] not in fixed_map]
    base_mask = 0
    for r in range(4):
        if o[r] in fixed_map and fixed_map[o[r]] == 1:
            base_mask |= (1 << (3 - r))
    mx = 0
    for sub in range(1 << len(free_b)):
        m00 = base_mask
        for idx, r in enumerate(free_b):
            if (sub >> idx) & 1:
                m00 |= (1 << (3 - r))
        val = abs(T[i][m00 | ba | bb] - T[i][m00 | ba] - T[i][m00 | bb] + T[i][m00])
        if val > mx:
            mx = val
    return Fraction(mx)


def invert_and_det_exact(M):
    """Exact Gauss-Jordan inverse and determinant of a k x k Fraction matrix."""
    k = len(M)
    A = [[M[r][c] for c in range(k)] + [Fraction(1 if r == c else 0) for c in range(k)] for r in range(k)]
    det = Fraction(1)
    for col in range(k):
        piv = None
        for r in range(col, k):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular Jacobian!")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        inv_pv = Fraction(1, 1) / pv
        for c in range(2 * k):
            A[col][c] *= inv_pv
        for r in range(k):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                for c in range(2 * k):
                    A[r][c] -= f * A[col][c]
    B = [row[k:] for row in A]
    return B, det


def main():
    t0 = time.time()
    cert_path = Path(__file__).resolve().parent / "cert_193_boxes.json"
    data = json.loads(cert_path.read_text())
    T = data["table"]
    exp_c = data["center_denom_exp"]
    exp_r = data["radius_exp"]
    den_c = 1 << exp_c
    r = Fraction(1, 1 << exp_r)
    boxes = data["boxes"]

    counts = {k: 0 for k in range(6)}
    facets = [0] * 10
    by_face = {}
    idx_sum = 0
    max_q = Fraction(0)
    max_ratio = Fraction(0)

    for b_idx, box in enumerate(boxes):
        act = box["active"]
        k = len(act)
        nums = [int(s) for s in box["center_num"]]
        c = [Fraction(n, den_c) for n in nums]
        fixed_map = {}
        for p in range(5):
            if p not in act:
                assert nums[p] in (0, den_c), f"Box {b_idx}: fixed coord {p} not 0 or 1"
                fixed_map[p] = 1 if nums[p] == den_c else 0
            else:
                assert r < c[p] < 1 - r, f"Box {b_idx}: active coord {p} box leaves (0,1)"

        face_key = (tuple(act), tuple(sorted(fixed_map.items())))
        by_face.setdefault(face_key, []).append((b_idx, c))

        if k == 0:
            for p in range(5):
                sgn = 1 if fixed_map[p] == 1 else -1
                val = eval_delta(T, p, c)
                assert sgn * val > 0, f"Pure vertex {b_idx} failed player {p}"
            idx_sum += 1
        else:
            # 1. Exact f(c) and Df(c)
            fc = [eval_delta(T, p, c) for p in act]
            J = [[Fraction(0)] * k for _ in range(k)]
            for row_i, pr in enumerate(act):
                g = eval_grad(T, pr, c)
                for col_i, pc in enumerate(act):
                    J[row_i][col_i] = g[pc]
            B, detJ = invert_and_det_exact(J)

            # 2. Exact L_i = sum_{a != b in act} max_corner |d^2 Delta_i / (dx_a dx_b)|
            L = []
            for pr in act:
                li = Fraction(0)
                for a in act:
                    for b in act:
                        if a != b:
                            li += corner_max_d2(T, pr, a, b, fixed_map)
                L.append(li)

            # 3. Contraction factor q = r * max_u sum_i |B_{u,i}| * L_i
            q = Fraction(0)
            for u in range(k):
                s_u = sum(abs(B[u][i]) * L[i] for i in range(k))
                if s_u * r > q:
                    q = s_u * r
            assert q < 1, f"Box {b_idx}: contraction failed q={float(q)}"

            # 4. Self-map bound ||B f(c)||_inf + q * r < r
            bf_norm = Fraction(0)
            for u in range(k):
                val_u = abs(sum(B[u][i] * fc[i] for i in range(k)))
                if val_u > bf_norm:
                    bf_norm = val_u
            assert bf_norm + q * r < r, f"Box {b_idx}: self-map failed ({float(bf_norm + q*r)} >= {float(r)})"

            if q > max_q:
                max_q = q
            ratio = (bf_norm + q * r) / r
            if ratio > max_ratio:
                max_ratio = ratio

            # 5. Fixed-player strict best-response margins across ENTIRE box Q!
            for p, v_p in fixed_map.items():
                sgn = 1 if v_p == 1 else -1
                val_c = eval_delta(T, p, c)
                M_p = sum(corner_max_d1(T, p, a, fixed_map) for a in act)
                assert sgn * val_c > r * M_p, f"Box {b_idx}: fixed player {p} margin failed!"

            # 6. Exact Harsanyi index = sgn(det(-Df(c))) = (-1)^k * sgn(det(Df(c)))
            sgn_det = 1 if detJ > 0 else -1
            idx_sum += -sgn_det if (k % 2 == 1) else sgn_det

            if k == 4:
                fp, fv = next(iter(fixed_map.items()))
                facets[fp * 2 + fv] += 1

        counts[k] += 1

    # 7. Pairwise disjointness on every face
    for face_key, items in by_face.items():
        act = face_key[0]
        for i in range(len(items)):
            for j in range(i + 1, len(items)):
                c1 = items[i][1]
                c2 = items[j][1]
                sep = max(abs(c1[p] - c2[p]) for p in act)
                assert sep > 2 * r, f"Boxes {items[i][0]} and {items[j][0]} overlap! sep={float(sep)}"

    total = sum(counts.values())
    assert total == 193, f"Expected 193, got {total}"
    assert idx_sum == 1, f"Expected Harsanyi index sum +1, got {idx_sum}"
    print(f"EXACT RATIONAL KRAWCZYK VERIFICATION PASSED ({time.time() - t0:.2f}s)!")
    print(f"  Total certified regular Nash equilibria: {total}")
    print(f"  Counts by #mixers (0..5): {[counts[k] for k in range(6)]}")
    print(f"  4-mixer facet breakdown:  {facets}")
    print(f"  Harsanyi index sum:       {idx_sum:+d}")
    print(f"  Worst contraction factor: q <= {float(max_q):.3e} (< 1)")
    print(f"  Worst self-map ratio:     (||Bf(c)|| + qr)/r <= {float(max_ratio):.3e} (< 1)")


if __name__ == "__main__":
    main()
