CXX ?= c++
LATEX = pdflatex -interaction=nonstopmode -halt-on-error
.PHONY: all verify
all: myers_ams.pdf

myers_ams.pdf: myers_ams.tex
	$(LATEX) $<
	$(LATEX) $<
	$(LATEX) $<

verify:
	mkdir -p build
	$(CXX) -std=c++17 -O3 -Wall -Wextra check.cpp -o build/check
	build/check 10 > build/check.txt
	diff -u check.txt build/check.txt
	python3 verify_myers.py > build/local_checks.txt
	diff -u local_checks.txt build/local_checks.txt
	python3 check_local.py > build/uniform_checks.txt
	diff -u uniform_checks.txt build/uniform_checks.txt
	$(CXX) -std=c++17 -O3 -Wall -Wextra crosscheck.cpp -o build/crosscheck
	build/crosscheck > build/crosscheck.txt
	diff -u crosscheck.txt build/crosscheck.txt
