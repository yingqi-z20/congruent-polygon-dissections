// Exhaust the genuine subsets, independently of the forced-pair iteration.
// The deterministic angular tests are a cross-check, not a cover.
#define main sweep_main
#include "fast.cpp"
#undef main
#include "pairs.hpp"
#include <random>
using Key = tuple<int, int, int>;
int main() {
  map<Key, vector<Family>> data;
  size_t subsets = 0;
  int j, d, ell, nx, ny;
  while (cin >> j >> d >> ell >> nx >> ny) {
    Family f{ell, vector<int>(ny), vector<int>(nx), {}};
    for (int &i : f.B) {
      ck(bool(cin >> i));
      i -= ell;
    }
    for (int &i : f.A)
      ck(bool(cin >> i));
    data[{j, d, ell}].push_back(std::move(f));
    subsets++;
  }
  ck(cin.eof() && subsets == 85952 && data.size() == 993);
  mt19937 gen(72943);
  I cells = 0, calls = 0, open = 0, improved = 0;
  auto number = [&](I limit) { return gen() % limit; };
  for (auto &[key, all] : data) {
    tie(j, d, ell) = key;
    auto groups = chains(j, d);
    auto it = find_if(groups.begin(), groups.end(),
                      [&](auto &f) { return f.ell == ell; });
    ck(it != groups.end());
    auto &f = *it;
    for (int sample = 0; sample < 72; sample++) {
      I y = number(sample % 3 ? N : 5 * F) + 1;
      I x = number(min(y, N - y + 1));
      I gap = sample % 4 ? F >> number(10) : 0;
      Region v{
          {{x, y, F}, {max(I(0), x - gap), y, F}, {x, min(N - x, y + gap), F}}};
      I l = number(N);
      Arc t{l, l + gap};
      bool possible = false;
      for (const auto &one : all) {
        if (one.ok(v, t) && contactSides(one, v, t))
          possible = true;
        ++calls;
      }
      ck(sameSet(f, v, t) == possible);
      bool plain = f.ok(v, t) && contactSides(f, v, t);
      ck(!possible || plain);
      ++cells;
      open += possible;
      improved += (plain && !possible);
    }
  }
  ck(calls == 72 * I(subsets) && improved > 0);
  cout << "families " << data.size() << " subsets " << subsets
       << " angular tests " << cells << " individual " << calls << " pass "
       << open << " extra exclusions " << improved << endl;
}
