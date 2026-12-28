declare ptr @taut_alloc(i64) allocsize(0)
declare void @taut_give(ptr, i32)
declare void @taut_free(i64)
declare i64 @taut_clone(i64)
declare i64 @taut_apply(i64, i32, ptr, i32)
declare void @taut_panic(ptr) noreturn
declare SLOW i32 @taut_z_cmp(i64, i64)
declare SLOW i64 @taut_z_add(i64, i64)
declare SLOW i64 @taut_z_sub(i64, i64)
declare SLOW i64 @taut_z_mul(i64, i64)
declare SLOW i64 @taut_z_div(i64, i64)
declare SLOW i64 @taut_z_rem(i64, i64)
declare SLOW i64 @taut_z_mod(i64, i64)
declare i64 @taut_str_len(i64)
declare i64 @taut_str_trim(i64)
declare i64 @taut_str_from_z(i64)
declare i64 @taut_str_to_z(i64)
declare i64 @taut_str_from_code(i64)
declare i64 @taut_str_concat(i64, i64)
declare i64 @taut_str_append(i64, i64)
declare i64 @taut_str_index_of(i64, i64)
declare i64 @taut_str_code_at(i64, i64)
declare i64 @taut_str_slice(i64, i64, i64)
declare i64 @taut_str_replace(i64, i64, i64)
declare i32 @taut_str_eq(i64, i64)
declare i32 @taut_str_contains(i64, i64)
declare i32 @taut_str_starts_with(i64, i64)
declare i32 @taut_str_is_z(i64)
declare i64 @taut_array_empty()
declare i64 @taut_array_fill(i64, i64)
declare i64 @taut_array_fold(i64, i64, i64)
declare i64 @taut_array_get(i64, i64)
declare i64 @taut_array_of(i64)
declare i64 @taut_array_pop(i64)
declare i64 @taut_array_push(i64, i64)
declare i64 @taut_array_set(i64, i64, i64)
declare i64 @taut_array_size(i64)
declare i64 @taut_array_sort(i64, i64)
declare i64 @taut_array_sort_integers(i64)
declare i64 @taut_array_to_list(i64)
declare i64 @taut_array_update(i64, i64, i64)
declare i64 @taut_bits_and(i64, i64)
declare i64 @taut_bits_or(i64, i64)
declare i64 @taut_bits_shl(i64, i64)
declare i64 @taut_bits_shr(i64, i64)
declare i64 @taut_bits_xor(i64, i64)
declare i64 @taut_bytes_concat(i64, i64)
declare i64 @taut_bytes_empty()
declare i64 @taut_bytes_get(i64, i64)
declare i64 @taut_bytes_index_of(i64, i64, i64)
declare i64 @taut_bytes_of(i64)
declare i64 @taut_bytes_size(i64)
declare i64 @taut_bytes_slice(i64, i64, i64)
declare i64 @taut_bytes_text(i64)
declare i64 @taut_bytes_to_list(i64)
declare i64 @taut_dict_alter(i64, i64, i64)
declare i64 @taut_dict_empty()
declare i64 @taut_dict_fold(i64, i64, i64)
declare i64 @taut_dict_get(i64, i64)
declare i64 @taut_dict_has(i64, i64)
declare i64 @taut_dict_put(i64, i64, i64)
declare i64 @taut_dict_remove(i64, i64)
declare i64 @taut_dict_size(i64)
declare i64 @taut_dict_to_list(i64)
declare i64 @taut_dict_update(i64, i64, i64, i64)
declare i64 @taut_float_abs(i64)
declare i64 @taut_float_add(i64, i64)
declare i64 @taut_float_at_most(i64, i64)
declare i64 @taut_float_bits(i64)
declare i64 @taut_float_decimal(i64, i64)
declare i64 @taut_float_div(i64, i64)
declare i64 @taut_float_equals(i64, i64)
declare i64 @taut_float_fixed(i64, i64)
declare i64 @taut_float_floor(i64)
declare i64 @taut_float_from_bits(i64)
declare i64 @taut_float_is_nan(i64)
declare i64 @taut_float_less(i64, i64)
declare i64 @taut_float_mul(i64, i64)
declare i64 @taut_float_negate(i64)
declare i64 @taut_float_of(i64)
declare i64 @taut_float_sub(i64, i64)
declare i64 @taut_float_text(i64)
declare i64 @taut_float_truncate(i64)
declare i64 @taut_hash_hmac(i64, i64)
declare i64 @taut_hash_pbkdf2(i64, i64, i64)
declare i64 @taut_hash_pbkdf2_more(i64, i64, i64)
declare i64 @taut_hash_sha256(i64)
declare i64 @taut_int_dict_alter(i64, i64, i64)
declare i64 @taut_int_dict_empty()
declare i64 @taut_int_dict_fold(i64, i64, i64)
declare i64 @taut_int_dict_get(i64, i64)
declare i64 @taut_int_dict_has(i64, i64)
declare i64 @taut_int_dict_put(i64, i64, i64)
declare i64 @taut_int_dict_remove(i64, i64)
declare i64 @taut_int_dict_size(i64)
declare i64 @taut_int_dict_to_list(i64)
declare i64 @taut_int_dict_update(i64, i64, i64, i64)
declare i64 @taut_text_bytes_of(i64)
declare SLOW void @taut_z_free(i64)
declare SLOW i64 @taut_z_clone(i64)
declare ptr @taut_array_find(i64, i64)
declare i64 @taut_array_fill_bytes(i64, i64)
declare ptr @taut_dict_find(i64, i64)
declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)
declare { i64, i1 } @llvm.ssub.with.overflow.i64(i64, i64)
declare { i64, i1 } @llvm.smul.with.overflow.i64(i64, i64)
declare i64 @taut_float_block(double)
declare double @taut_float_of_large(i64)
declare double @llvm.sqrt.f64(double)
declare double @llvm.fabs.f64(double)
declare i64 @llvm.fshl.i64(i64, i64, i64)
define internal double @float_add(double %a, double %b) alwaysinline {
  %r = fadd double %a, %b
  ret double %r
}
define internal double @float_sub(double %a, double %b) alwaysinline {
  %r = fsub double %a, %b
  ret double %r
}
define internal double @float_mul(double %a, double %b) alwaysinline {
  %r = fmul double %a, %b
  ret double %r
}
define internal double @float_div(double %a, double %b) alwaysinline {
  %r = fdiv double %a, %b
  ret double %r
}
define internal double @float_negate(double %a) alwaysinline {
  %r = fneg double %a
  ret double %r
}
define internal double @float_value(i64 %v) alwaysinline {
  %word = trunc i64 %v to i1
  br i1 %word, label %number, label %block, !prof !1000000
number:
  %s = lshr i64 %v, 1
  %m = and i64 %s, 1
  %w = xor i64 %v, %m
  %i = call i64 @llvm.fshl.i64(i64 %w, i64 %w, i64 61)
  %d = bitcast i64 %i to double
  ret double %d
block:
  %p = inttoptr i64 %v to ptr
  %a = getelementptr i8, ptr %p, i64 8
  %e = load double, ptr %a
  ret double %e
}
define internal i64 @float_box(double %d) alwaysinline {
  %i = bitcast double %d to i64
  %w = call i64 @llvm.fshl.i64(i64 %i, i64 %i, i64 3)
  %n = add i64 %w, 1
  %m = and i64 %n, 2
  %usual = icmp ne i64 %m, 0
  br i1 %usual, label %word, label %block, !prof !1000000
word:
  %r = or i64 %w, 1
  ret i64 %r
block:
  %b = call i64 @taut_float_block(double %d)
  ret i64 %b
}
define internal i64 @taut_float_sqrt(i64 %v) {
  %d = call double @float_value(i64 %v)
  %r = call double @llvm.sqrt.f64(double %d)
  %b = call i64 @float_box(double %r)
  ret i64 %b
}
define internal double @float_of(i64 %v) alwaysinline {
  %word = trunc i64 %v to i1
  br i1 %word, label %small, label %large, !prof !1000000
small:
  %n = ashr i64 %v, 1
  %d = sitofp i64 %n to double
  ret double %d
large:
  %e = call double @taut_float_of_large(i64 %v)
  ret double %e
}
define internal void @drop(i64 %v) alwaysinline {
  %word = trunc i64 %v to i1
  br i1 %word, label %done, label %block
block:
  call void @taut_free(i64 %v)
  br label %done
done:
  ret void
}
define internal void @drop_integer(i64 %v) alwaysinline {
  %word = trunc i64 %v to i1
  br i1 %word, label %done, label %block, !prof !1000000
block:
  call SLOW void @taut_z_free(i64 %v)
  br label %done
done:
  ret void
}
define internal i64 @dup_integer(i64 %v) alwaysinline {
  %word = trunc i64 %v to i1
  br i1 %word, label %done, label %block, !prof !1000000
block:
  %c = call SLOW i64 @taut_z_clone(i64 %v)
  ret i64 %c
done:
  ret i64 %v
}
define internal i64 @dup(i64 %v) alwaysinline {
  %word = trunc i64 %v to i1
  br i1 %word, label %done, label %block
block:
  %c = call i64 @taut_clone(i64 %v)
  ret i64 %c
done:
  ret i64 %v
}
define internal i1 @eq(i64 %a, i64 %b) alwaysinline {
  %both = and i64 %a, %b
  %small = trunc i64 %both to i1
  br i1 %small, label %words, label %general, !prof !1000000
words:
  %r = icmp eq i64 %a, %b
  ret i1 %r
general:
  %g = call SLOW i32 @taut_z_cmp(i64 %a, i64 %b)
  %s = icmp eq i32 %g, 0
  ret i1 %s
}
define internal i1 @slt(i64 %a, i64 %b) alwaysinline {
  %both = and i64 %a, %b
  %small = trunc i64 %both to i1
  br i1 %small, label %words, label %general, !prof !1000000
words:
  %r = icmp slt i64 %a, %b
  ret i1 %r
general:
  %g = call SLOW i32 @taut_z_cmp(i64 %a, i64 %b)
  %s = icmp slt i32 %g, 0
  ret i1 %s
}
define internal i1 @sle(i64 %a, i64 %b) alwaysinline {
  %both = and i64 %a, %b
  %small = trunc i64 %both to i1
  br i1 %small, label %words, label %general, !prof !1000000
words:
  %r = icmp sle i64 %a, %b
  ret i1 %r
general:
  %g = call SLOW i32 @taut_z_cmp(i64 %a, i64 %b)
  %s = icmp sle i32 %g, 0
  ret i1 %s
}

define internal i64 @add(i64 %a, i64 %b) alwaysinline {
  %both = and i64 %a, %b
  %small = trunc i64 %both to i1
  br i1 %small, label %words, label %general, !prof !1000000
words:
  %a0 = sub i64 %a, 1
  %p = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %a0, i64 %b)
  %r = extractvalue { i64, i1 } %p, 0
  %over = extractvalue { i64, i1 } %p, 1
  br i1 %over, label %general, label %done, !prof !1000001
done:
  ret i64 %r
general:
  %g = call SLOW i64 @taut_z_add(i64 %a, i64 %b)
  ret i64 %g
}
define internal i64 @sub(i64 %a, i64 %b) alwaysinline {
  %both = and i64 %a, %b
  %small = trunc i64 %both to i1
  br i1 %small, label %words, label %general, !prof !1000000
words:
  %b0 = sub i64 %b, 1
  %p = call { i64, i1 } @llvm.ssub.with.overflow.i64(i64 %a, i64 %b0)
  %r = extractvalue { i64, i1 } %p, 0
  %over = extractvalue { i64, i1 } %p, 1
  br i1 %over, label %general, label %done, !prof !1000001
done:
  ret i64 %r
general:
  %g = call SLOW i64 @taut_z_sub(i64 %a, i64 %b)
  ret i64 %g
}
define internal i64 @mul(i64 %a, i64 %b) alwaysinline {
  %both = and i64 %a, %b
  %small = trunc i64 %both to i1
  br i1 %small, label %words, label %general, !prof !1000000
words:
  %x = ashr i64 %a, 1
  %b0 = sub i64 %b, 1
  %p = call { i64, i1 } @llvm.smul.with.overflow.i64(i64 %x, i64 %b0)
  %r0 = extractvalue { i64, i1 } %p, 0
  %over = extractvalue { i64, i1 } %p, 1
  %r = or i64 %r0, 1
  br i1 %over, label %general, label %done, !prof !1000001
done:
  ret i64 %r
general:
  %g = call SLOW i64 @taut_z_mul(i64 %a, i64 %b)
  ret i64 %g
}
define internal i64 @div(i64 %a, i64 %b) alwaysinline {
  %both = and i64 %a, %b
  %small = trunc i64 %both to i1
  br i1 %small, label %words, label %general, !prof !1000000
words:
  %x = ashr i64 %a, 1
  %y = ashr i64 %b, 1
  %y1 = add i64 %y, 1
  %over = icmp ult i64 %y1, 2
  %safe = select i1 %over, i64 1, i64 %y
  %q = sdiv i64 %x, %safe
  %q2 = shl i64 %q, 1
  %r = or i64 %q2, 1
  br i1 %over, label %general, label %done, !prof !1000001
done:
  ret i64 %r
general:
  %g = call SLOW i64 @taut_z_div(i64 %a, i64 %b)
  ret i64 %g
}
define internal i64 @rem(i64 %a, i64 %b) alwaysinline {
  %both = and i64 %a, %b
  %small = trunc i64 %both to i1
  br i1 %small, label %words, label %general, !prof !1000000
words:
  %x = ashr i64 %a, 1
  %y = ashr i64 %b, 1
  %y1 = add i64 %y, 1
  %over = icmp ult i64 %y1, 2
  %safe = select i1 %over, i64 1, i64 %y
  %q = srem i64 %x, %safe
  %q2 = shl i64 %q, 1
  %r = or i64 %q2, 1
  br i1 %over, label %general, label %done, !prof !1000001
done:
  ret i64 %r
general:
  %g = call SLOW i64 @taut_z_rem(i64 %a, i64 %b)
  ret i64 %g
}
define internal i64 @mod(i64 %a, i64 %b) alwaysinline {
  %both = and i64 %a, %b
  %small = trunc i64 %both to i1
  br i1 %small, label %words, label %general, !prof !1000000
words:
  %x = ashr i64 %a, 1
  %y = ashr i64 %b, 1
  %y1 = add i64 %y, 1
  %over = icmp ult i64 %y1, 2
  %safe = select i1 %over, i64 1, i64 %y
  %s = srem i64 %x, %safe
  %neg = icmp slt i64 %s, 0
  %abs = call i64 @llvm.abs.i64(i64 %safe, i1 false)
  %add = select i1 %neg, i64 %abs, i64 0
  %q = add i64 %s, %add
  %q2 = shl i64 %q, 1
  %r = or i64 %q2, 1
  br i1 %over, label %general, label %done, !prof !1000001
done:
  ret i64 %r
general:
  %g = call SLOW i64 @taut_z_mod(i64 %a, i64 %b)
  ret i64 %g
}
declare i64 @llvm.abs.i64(i64, i1)
!1000000 = !{!"branch_weights", i32 2000, i32 1}
!1000001 = !{!"branch_weights", i32 1, i32 2000}

define internal { i64, i1 } @raw_add(i64 %a, i64 %b) alwaysinline {
  %p = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %a, i64 %b)
  %r = extractvalue { i64, i1 } %p, 0
  %bad = extractvalue { i64, i1 } %p, 1
  %over = or i1 %bad, false
  %p0 = insertvalue { i64, i1 } poison, i64 %r, 0
  %p1 = insertvalue { i64, i1 } %p0, i1 %over, 1
  ret { i64, i1 } %p1
}
define internal { i64, i1 } @raw_sub(i64 %a, i64 %b) alwaysinline {
  %p = call { i64, i1 } @llvm.ssub.with.overflow.i64(i64 %a, i64 %b)
  %r = extractvalue { i64, i1 } %p, 0
  %bad = extractvalue { i64, i1 } %p, 1
  %over = or i1 %bad, false
  %p0 = insertvalue { i64, i1 } poison, i64 %r, 0
  %p1 = insertvalue { i64, i1 } %p0, i1 %over, 1
  ret { i64, i1 } %p1
}
define internal { i64, i1 } @raw_mul(i64 %a, i64 %b) alwaysinline {
  %p = call { i64, i1 } @llvm.smul.with.overflow.i64(i64 %a, i64 %b)
  %r = extractvalue { i64, i1 } %p, 0
  %bad = extractvalue { i64, i1 } %p, 1
  %over = or i1 %bad, false
  %p0 = insertvalue { i64, i1 } poison, i64 %r, 0
  %p1 = insertvalue { i64, i1 } %p0, i1 %over, 1
  ret { i64, i1 } %p1
}
define internal { i64, i1 } @raw_div(i64 %a, i64 %b) alwaysinline {
  %b1 = add i64 %b, 1
  %bad = icmp ult i64 %b1, 2
  %safe = select i1 %bad, i64 1, i64 %b
  %r = sdiv i64 %a, %safe
  %over = or i1 %bad, false
  %p0 = insertvalue { i64, i1 } poison, i64 %r, 0
  %p1 = insertvalue { i64, i1 } %p0, i1 %over, 1
  ret { i64, i1 } %p1
}
define internal { i64, i1 } @raw_rem(i64 %a, i64 %b) alwaysinline {
  %b1 = add i64 %b, 1
  %bad = icmp ult i64 %b1, 2
  %safe = select i1 %bad, i64 1, i64 %b
  %r = srem i64 %a, %safe
  %over = or i1 %bad, false
  %p0 = insertvalue { i64, i1 } poison, i64 %r, 0
  %p1 = insertvalue { i64, i1 } %p0, i1 %over, 1
  ret { i64, i1 } %p1
}
define internal { i64, i1 } @raw_mod(i64 %a, i64 %b) alwaysinline {
  %b1 = add i64 %b, 1
  %bad = icmp ult i64 %b1, 2
  %safe = select i1 %bad, i64 1, i64 %b
  %s = srem i64 %a, %safe
  %neg = icmp slt i64 %s, 0
  %abs = call i64 @llvm.abs.i64(i64 %safe, i1 false)
  %add = select i1 %neg, i64 %abs, i64 0
  %r = add i64 %s, %add
  %over = or i1 %bad, false
  %p0 = insertvalue { i64, i1 } poison, i64 %r, 0
  %p1 = insertvalue { i64, i1 } %p0, i1 %over, 1
  ret { i64, i1 } %p1
}
declare i64 @taut_z_of(i64)
declare ptr @taut_array_at(i64, i64)
declare ptr @taut_int_dict_find_at(i64, i64)
declare ptr @taut_int_dict_find(i64, i64)
declare i64 @taut_array_get_at(i64, i64)
declare i64 @taut_array_set_at(i64, i64, i64)
declare i64 @taut_array_update_at(i64, i64, i64)
declare i64 @taut_bytes_get_at(i64, i64)
declare i64 @taut_int_dict_alter_at(i64, i64, i64)
declare i64 @taut_int_dict_get_at(i64, i64)
declare i64 @taut_int_dict_has_at(i64, i64)
declare i64 @taut_int_dict_put_at(i64, i64, i64)
declare i64 @taut_int_dict_remove_at(i64, i64)
declare i64 @taut_int_dict_update_at(i64, i64, i64, i64)
define internal i64 @box(i64 %n) alwaysinline {
  %d = shl i64 %n, 1
  %h = ashr i64 %d, 1
  %fits = icmp eq i64 %h, %n
  br i1 %fits, label %word, label %big, !prof !1000000
word:
  %w = or i64 %d, 1
  ret i64 %w
big:
  %b = call i64 @taut_z_of(i64 %n)
  ret i64 %b
}
define internal i64 @whole(i64 %v, i1 %plain) alwaysinline {
  br i1 %plain, label %number, label %done, !prof !1000000
number:
  %b = call i64 @box(i64 %v)
  ret i64 %b
done:
  ret i64 %v
}
define internal i1 @too_large(i64 %v) alwaysinline {
  %word = trunc i64 %v to i1
  %large = xor i1 %word, true
  ret i1 %large
}

