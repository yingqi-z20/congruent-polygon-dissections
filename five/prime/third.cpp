// Use the common order-three checker with a depth limit of twelve in every band.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main original_third_main
#include "../h3/verify.cpp"
#undef main
#pragma GCC diagnostic pop
int main(int argc, char** argv) {
    must(argc == 4);
    int n = atoi(argv[1]), parts = atoi(argv[2]), index = atoi(argv[3]);
    must(5 <= n && n <= 50 && 0 <= index && index < parts && parts <= H/2);
    Cover run(n);
    run.limit = MAXD;
    run.run(index, parts);
}
