LATEX = pdflatex -interaction=nonstopmode -halt-on-error
SOURCES = main.tex references.tex $(wildcard sections/*.tex appendices/*.tex)

.PHONY: all
all: main.pdf

main.pdf: $(SOURCES)
	mkdir -p build
	$(LATEX) -output-directory=build main.tex
	$(LATEX) -output-directory=build main.tex
	$(LATEX) -output-directory=build main.tex
	! grep -E 'undefined references|undefined citations|Overfull|multiply defined' build/main.log
	install -m 644 build/main.pdf main.pdf
