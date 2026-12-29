#pragma once
// The two rows at L_a,L_{-b} give a common sign for all X contacts
// strictly between b and N/2-a, and the opposite sign on the other side.
// For interval endpoints we may use the nonresonance 2 h t not integral.
inline bool contactSides(const Chain &f, const Region &V, Arc t) {
    auto a = V.bounds(1, 0), b = V.bounds(0, 1);
    I width = N / 2 - b.r - a.r;
    if (width <= 0)
        return true;
    bool upper = false, lower = false;
    for (int j : f.B) {
        Arc r = t + j * D2;
        upper |= mod(r.l - b.r, N) + r.width() <= width;
        lower |= mod(r.l - b.r - N / 2, N) + r.width() <= width;
        if (upper && lower)
            return false;
    }
    return true;
}
