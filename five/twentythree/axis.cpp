// Use one common reflection sign across all X contacts.
// In the first such pass, leave J=0 unchanged for a dedicated pass.
#define P19_DRIFT
#define P19_REDUCE
#define P19_AXIS
#define main sweep_main
#include "fast.cpp"
#undef main

int main(int argc, char **argv) {
    if (argc == 2 || stoi(argv[1]) != 0)
        return sweep_main(argc, argv);
    ck(argc == 12 && string(argv[11]) == "resume");
    int d = stoi(argv[2]), idx = stoi(argv[8]);
    ck(d == 10 && idx >= 0 && idx < 2);
    int n = 0;
    string line;
    while (getline(cin, line)) {
        Domain q;
        q.read(line);
        cout << line << "\n";
        ++n;
    }
    ck(n > 0);
    cout << "scan 0 " << d << " idx " << idx << " forms 1 jobs " << n << " domains " << n
         << " trials 0 nodes 0 probes 0 over 0 open " << n << " cpu " << Sweep::cpu() << endl;
    return 1;
}
