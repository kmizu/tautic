package main

import (
	"fmt"
	"os"
	"strings"
)

type counts struct {
	word string
	n    int
	next *counts
}

func main() {
	data, err := os.ReadFile(os.Args[1])
	if err != nil {
		panic(err)
	}
	text := string(data)
	var list *counts
	for {
		word, rest, found := strings.Cut(text, " ")
		if !found {
			break
		}
		text = rest
		p := &list
		for *p != nil && (*p).word != word {
			p = &(*p).next
		}
		if *p == nil {
			*p = &counts{word: word}
		}
		(*p).n++
	}
	distinct, most := 0, 0
	for p := list; p != nil; p = p.next {
		distinct++
		most = max(most, p.n)
	}
	fmt.Println(distinct, most)
}
