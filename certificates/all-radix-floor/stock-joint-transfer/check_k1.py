"""Exact relaxed cost/geometry exclusion for one FORS tree below 4,085 bytes."""

BUDGET = 10_000_000
BYTE_LIMIT = 4084
CAPACITY = 2**128


def main():
    # The stock risk for k=1 is the chance of at least one match among q
    # independent joint position/leaf trials, hence at least 2^(-h-a) for q>0.
    # Signer work >= 2*2^a gives a<=22, so security requires h>=106.
    # Relax signer work to d*(2^u*(l*w+2)-1); this bounds u and w.
    max_height_words = (BYTE_LIMIT - 32) // 16
    max_a = (BUDGET // 2).bit_length() - 1
    max_u = (BUDGET + 1).bit_length() - 1
    checked = 0
    for d in range(1, max_height_words + 1):
        for u in range(1, max_u + 1):
            height = d * u
            if height + max_a < 128:
                continue
            length_limit = ((BYTE_LIMIT - 32 - 4*d) // 16 - height) // d
            max_length_times_radix = (BUDGET // d + 1) // 2**u - 2
            for length in range(1, length_limit + 1):
                radix = max_length_times_radix // length
                if radix >= 2:
                    checked += 1
                    if radix**length >= CAPACITY:
                        raise ValueError(f'Relaxed candidate: {d=}, {u=}, {length=}, {radix=}')
    print(f'No k=1 candidates at or below {BYTE_LIMIT} B ({checked} relaxed terminals).')


if __name__ == '__main__':
    main()
