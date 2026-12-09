CXX := /usr/bin/clang++
BUILD_DIR ?= ../../scratch/phase0_l3_final4/cpp
TARGET := $(BUILD_DIR)/phase0_cli

OMP_INC := /opt/homebrew/opt/libomp/include
OMP_LIB := /opt/homebrew/opt/libomp/lib
HIGHS_INC := /opt/homebrew/opt/highs/include/highs
HIGHS_LIB := /opt/homebrew/opt/highs/lib

CXXFLAGS := -O3 -mcpu=native -std=c++20 -Wall -Wextra -Wno-unused-parameter \
	-Xpreprocessor -fopenmp \
	-I$(OMP_INC) -I$(HIGHS_INC) -I.

LDFLAGS := -L$(OMP_LIB) -Wl,-rpath,$(OMP_LIB) -lomp \
	-L$(HIGHS_LIB) -Wl,-rpath,$(HIGHS_LIB) -lhighs \
	-lz

HEADERS := exact_bigint.hpp json_arena.hpp exact_kernel.hpp highs_solver.hpp

.PHONY: all clean

all: $(TARGET)

$(TARGET): phase0_cli.cpp $(HEADERS)
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) phase0_cli.cpp $(LDFLAGS) -o $(TARGET)

clean:
	rm -rf $(BUILD_DIR)
