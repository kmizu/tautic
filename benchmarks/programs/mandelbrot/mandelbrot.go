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

const one = 1 << 24

func escape(cx, cy int64) int64 {
	x, y := int64(0), int64(0)
	for i := int64(0); ; i++ {
		xx, yy := x*x/one, y*y/one
		if i == 200 || xx+yy > 4*one {
			return i
		}
		x, y = xx-yy+cx, 2*x*y/one+cy
	}
}

func main() {
	n, total := size(), int64(0)
	for py := int64(0); py < n; py++ {
		for px := int64(0); px < n; px++ {
			total += escape(px*3*one/n-2*one, py*2*one/n-one)
		}
	}
	fmt.Println(total)
}
