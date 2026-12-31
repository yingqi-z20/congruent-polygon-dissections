"""Split only long direction bands, with a closed common endpoint."""


def slices(row):
    left, raw = row.split(" T ")
    coords = list(map(int, raw.split()))
    bands = list(zip(coords[::2], coords[1::2], strict=True))
    step = 1 << 13
    if sum(b - a for a, b in bands) <= step:
        yield row
        return
    for a, b in bands:
        if a >= b:
            raise ValueError("empty direction band")
        while a < b:
            z = min(a + step, b)
            yield f"{left} T {a} {z}"
            a = z
