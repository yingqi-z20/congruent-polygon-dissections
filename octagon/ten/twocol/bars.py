"""Two-row three-point blocks in 双行间距.md."""
if not __debug__:
    raise RuntimeError("Enable assertions")


def test(b):
    w = 5-b
    p = 1+(1 << (w-1))+(1 << w)
    m = 1+2+(1 << w)

    def step(states, U, V):
        out = set()
        for r, t in states:
            for a in (0, p):
                for c in (0, m):
                    if r & a or t & c:
                        continue
                    f = U-((r | a) & 1)
                    if f == V-((t | c) & 1) and f >= 0:
                        out.add(((r | a) >> 1, (t | c) >> 1))
        return out

    states = {(0, 0)}
    for j in range(b):
        states = step(states, 0, 1)
    start = states
    rows, endings = [], []
    for i in range(5):
        (row,) = states
        rows.append(row)
        end = states
        for j in range(b):
            end = step(end, 1, 0)
        if (0, 0) in end:
            endings.append(i)
        states = step(states, 1, 1)
    assert states == start and endings == [5-b]
    print("b", b, "states", rows, "end indices", endings)


for b in (1, 2):
    test(b)
