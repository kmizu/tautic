package main

import (
	"fmt"
	"math"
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

func cell(i, j int64) float64 {
	return 1 / float64((i+j)*(i+j+1)/2+i+1)
}

func times(v []float64) []float64 {
	result := make([]float64, 0, len(v))
	for i := range v {
		sum := 0.0
		for j, x := range v {
			sum += cell(int64(i), int64(j)) * x
		}
		result = append(result, sum)
	}
	return result
}

func transposed(v []float64) []float64 {
	result := make([]float64, 0, len(v))
	for i := range v {
		sum := 0.0
		for j, x := range v {
			sum += cell(int64(j), int64(i)) * x
		}
		result = append(result, sum)
	}
	return result
}

func dot(a, b []float64) float64 {
	sum := 0.0
	for i, x := range a {
		sum += x * b[i]
	}
	return sum
}

func main() {
	u := make([]float64, size())
	for i := range u {
		u[i] = 1
	}
	v := transposed(times(u))
	for range 9 {
		u = transposed(times(v))
		v = transposed(times(u))
	}
	fmt.Printf("%.9f\n", 1/math.Sqrt(dot(u, v)/dot(v, v)))
}
