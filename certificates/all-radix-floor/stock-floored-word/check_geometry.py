#!/usr/bin/env python3
published = 1 << 128
best = (0, 0, 0, 0, 0)
checked = 0
for d in range(1, 254):
    for u in range(1, 24):
        h = d * u
        if not 106 <= h <= 253:
            continue
        max_product = max(0, (10_000_000 // d + 1) // (1 << u) - 2)
        for length in range(1, (253 - h) // d + 1):
            radix = max_product // length
            capacity = radix ** (length + 1)
            assert capacity <= published
            checked += 1
            best = max(best, (capacity, d, u, length, radix))
capacity, d, u, length, radix = best
print(f"checked={checked} max={capacity} bit_length={capacity.bit_length()} d={d} u={u} length={length} radix={radix}")
