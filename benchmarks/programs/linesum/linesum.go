package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
)

func main() {
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	defer f.Close()
	total := int64(0)
	lines := bufio.NewScanner(f)
	for lines.Scan() {
		n, err := strconv.ParseInt(lines.Text(), 10, 64)
		if err != nil {
			panic(err)
		}
		total += n
	}
	if err := lines.Err(); err != nil {
		panic(err)
	}
	fmt.Println(total)
}
