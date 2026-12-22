# Wombat4 zero-Python C99 seed bootstrap & development Makefile
CC           ?= cc
CFLAGS       ?= -std=c99 -O2 -Wall -Wextra -Werror
BUILD_DIR    ?= build
WLIB         ?= wlib
RUNTIME      ?= runtime
SEED         ?= bootstrap/wombat_c.c
COMPILER_SRC ?= compiler_w/wombat_c.w

.PHONY: all bootstrap update-seed test test-quick clean

all: bootstrap

# Pure C99 -> Stage 1 (seed) -> Stage 2 (wombat_c) -> Stage 3 fixed-point verification (ZERO Python!)
bootstrap: $(BUILD_DIR)/wombat_c

$(BUILD_DIR)/wombat_seed: $(SEED) $(RUNTIME)/wombat_rt.h $(RUNTIME)/wombat_rt.c
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -pthread -I$(RUNTIME) $(SEED) $(RUNTIME)/wombat_rt.c -lm -o $@

$(BUILD_DIR)/wombat_c: $(BUILD_DIR)/wombat_seed $(COMPILER_SRC) $(wildcard compiler_w/*.wh)
	./$(BUILD_DIR)/wombat_seed build-c $(WLIB) $(RUNTIME) $(COMPILER_SRC) $@
	./$@ emit-c $(WLIB) $(COMPILER_SRC) $(BUILD_DIR)/wombat_stage3.c
	cmp $@.c $(BUILD_DIR)/wombat_stage3.c
	@echo "[bootstrap] OK: $@ (Stage 2 == Stage 3 bit-for-bit fixed point, zero Python)"

# Refresh bootstrap/wombat_c.c after verifying the Stage 2 == Stage 3 fixed point
update-seed: bootstrap
	cp $(BUILD_DIR)/wombat_c.c $(SEED)
	cmp $(SEED) $(BUILD_DIR)/wombat_stage3.c
	@echo "[bootstrap] Updated $(SEED) from verified fixed point"

test: bootstrap
	./tests/run_tests.sh

test-quick: bootstrap
	WOMBAT_TEST_QUICK=1 ./tests/run_tests.sh

clean:
	rm -rf $(BUILD_DIR)
