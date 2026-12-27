export SOURCE_DATE_EPOCH = 1798243200
export FORCE_SOURCE_DATE = 1
.PHONY: pdf check lean
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build half.tex
	cp build/half.pdf paper/half.pdf
check:
	python3 -B check.py
lean:
	cd lean && ./check.sh
