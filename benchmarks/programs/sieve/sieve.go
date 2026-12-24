package main

import (
	"fmt"
	"os"
	"strconv"
)

func size() int64 {
	n, err := strconv.ParseInt(os.Args[1], 10, 64)
	if err != nil {
		panic(err)
	}
	return n
}

type flags struct {
	set       bool
	low, high *flags
}

func build(width int64) *flags {
	if width == 1 {
		return &flags{set: true}
	}
	return &flags{low: build(width / 2), high: build(width / 2)}
}

func (t *flags) find(width, i int64) *flags {
	for t.low != nil {
		width /= 2
		if i < width {
			t = t.low
		} else {
			t = t.high
			i -= width
		}
	}
	return t
}

func (t *flags) count() int64 {
	if t.low != nil {
		return t.low.count() + t.high.count()
	}
	if t.set {
		return 1
	}
	return 0
}

func main() {
	width := int64(1) << size()
	t := build(width)
	for p := int64(2); p*p < width; p++ {
		if t.find(width, p).set {
			for i := p * p; i < width; i += p {
				t.find(width, i).set = false
			}
		}
	}
	fmt.Println(t.count() - 2)
}
