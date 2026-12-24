package main

import (
	"fmt"
	"os"
	"strings"
)

func main() {
	data, err := os.ReadFile(os.Args[1])
	if err != nil {
		panic(err)
	}
	counts, most := map[string]int{}, 0
	for _, word := range strings.Fields(string(data)) {
		counts[word]++
		most = max(most, counts[word])
	}
	fmt.Println(len(counts), most)
}
