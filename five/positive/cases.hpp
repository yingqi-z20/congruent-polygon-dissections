#pragma once
// Both the normalized verifier and the ordinary scan use this exact list.
namespace Near {
constexpr int scale = 96;
struct Case { int a,b,t; };
constexpr Case cases[] = {
    {0,1,4},{0,1,5},{0,1,6},{0,1,7},{0,1,8},{0,1,9},
    {1,1,5},{1,1,6},{1,4,10},{2,2,2},{2,2,9}
};
}
