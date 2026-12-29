"""Exact maximum of full orthogonal crosses. All lengths and costs are integers."""
import sys


def loss(d: int) -> int:
    """Fewest missing cells on one side for a boundary saving of d."""
    return ((d + 1) * (d + 1)) // 4


def capacity(height: int, width: int, b: int) -> int:
    """Largest number of centers with external vertex boundary at most b."""
    if b < 4 or height <= 0 or width <= 0:
        return 0
    limit = (b - 2) // 2
    h, w = min(height, limit), min(width, limit)
    d = max(0, 2 * (h + w) - b)
    return h * w - loss(d // 2) - loss((d + 1) // 2)


def maximum(n: int, r: int, m: int) -> int:
    """Return the exact number. The board has n rows, r columns, m occupied cells."""
    if n < 1 or r < 1 or not 0 <= m <= n * r:
        raise ValueError("require n,r >= 1 and 0 <= m <= n*r")
    if min(n, r) < 3:
        return 0
    height, width = n - 2, r - 2
    lo, hi = 0, min(height * width, m)
    while lo < hi:
        k = (lo + hi + 1) // 2
        if k <= capacity(height, width, m - k):
            lo = k
        else:
            hi = k - 1
    return lo


def main() -> None:
    """Read three unsigned binary strings separated by whitespace, print one."""
    parts = sys.stdin.buffer.read().split()
    if len(parts) != 3 or any(token.strip(b"01") for token in parts):
        raise SystemExit("expected three unsigned binary integers n r m")
    print(format(maximum(*(int(token, 2) for token in parts)), "b"))


if __name__ == "__main__":
    main()
