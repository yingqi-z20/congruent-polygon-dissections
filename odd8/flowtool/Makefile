CXXFLAGS ?= -O3 -std=c++17 -march=native
all: checkpoint extend complete unpack projected lscorrect mergezero build20
checkpoint: checkpoint.cpp pivot.hpp
	$(CXX) $(CXXFLAGS) $< -o $@
extend: extend.cpp rescue.hpp park.hpp
	$(CXX) $(CXXFLAGS) $< -o $@
complete: complete.cpp pivot.hpp
	$(CXX) $(CXXFLAGS) $< -o $@
unpack: unpack.cpp
	$(CXX) $(CXXFLAGS) $< -o $@
projected: projected.cpp
	$(CXX) $(CXXFLAGS) $< -o $@
lscorrect: lscorrect.cpp projected.cpp
	$(CXX) $(CXXFLAGS) $< -o $@
mergezero: mergezero.cpp
	$(CXX) $(CXXFLAGS) $< -o $@
build20: build20.cpp endpoints.hpp flag20.example
	$(CXX) $(CXXFLAGS) $< -o $@
