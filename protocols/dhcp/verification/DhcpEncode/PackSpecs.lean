import FictionetProtoDhcp

/-! # Sole-owner body equations for DHCP option packer helpers -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

namespace DhcpEncode

theorem relax_eq (table : Array U8 32768#usize) (idx : Usize) (val : U8) :
    dhcp.relax table idx val = (do
      let cur ← Array.index_usize table idx
      if (cur = 255#u8) || (val > cur)
      then Array.update table idx val
      else ok table) := rfl

theorem split_item_alloc_eq (len rem_f rem_s : Usize) (ef es : Bool) :
    dhcp.split_item_alloc len rem_f rem_s ef es = (do
      let r ← dhcp.chunk_rem len
      let i ← dhcp.area_cap rem_f
      let i1 ← dhcp.area_cap rem_s
      let cap_sum ← i + i1
      if r > cap_sum
      then ok none
      else
        if ef && (¬ es)
        then
          let i2 ← r + 2#usize
          if rem_s >= i2
          then ok (some (0#usize, i2))
          else
            if (rem_s >= 2#usize) && (rem_f >= 2#usize)
            then
              let i3 ← r + 4#usize
              let bf ← i3 - rem_s
              if bf <= rem_f
              then ok (some (bf, rem_s))
              else ok none
            else ok none
        else
          let i2 ← r + 2#usize
          if rem_f >= i2
          then ok (some (i2, 0#usize))
          else
            if (rem_f >= 2#usize) && (rem_s >= 2#usize)
            then
              let i3 ← r + 4#usize
              let bs ← i3 - rem_f
              if bs <= rem_s
              then ok (some (rem_f, bs))
              else ok none
            else ok none) := rfl

theorem find_prev_loop0_eq (dp : Array U8 32768#usize) (i i1 i2 i3 w exp : Usize)
    (need_g : U8) (ef0 : Usize) :
    dhcp.find_prev_loop0 dp i i1 i2 i3 w exp need_g ef0 = (do
      if ef0 < 2#usize
      then
        let i4 ← lift (ef0 ||| exp)
        if i4 = i
        then
          let i5 ← i2 - w
          let i6 ← dhcp.dp_idx ef0 i1 i5 i3
          let pg ← Array.index_usize dp i6
          if (pg != 255#u8) && (pg >= need_g)
          then ok (some { ef := ef0, es := i1, f := i5, s := i3, g := pg })
          else
            let ef01 ← ef0 + 1#usize
            dhcp.find_prev_loop0 dp i i1 i2 i3 w exp need_g ef01
        else
          let ef01 ← ef0 + 1#usize
          dhcp.find_prev_loop0 dp i i1 i2 i3 w exp need_g ef01
      else ok none) := by
  rw [dhcp.find_prev_loop0]

theorem find_prev_loop1_eq (dp : Array U8 32768#usize) (i i1 i2 i3 w exp : Usize)
    (need_g : U8) (es0 : Usize) :
    dhcp.find_prev_loop1 dp i i1 i2 i3 w exp need_g es0 = (do
      if es0 < 2#usize
      then
        let i4 ← lift (es0 ||| exp)
        if i4 = i1
        then
          let i5 ← i3 - w
          let i6 ← dhcp.dp_idx i es0 i2 i5
          let pg ← Array.index_usize dp i6
          if (pg != 255#u8) && (pg >= need_g)
          then ok (some { ef := i, es := es0, f := i2, s := i5, g := pg })
          else
            let es01 ← es0 + 1#usize
            dhcp.find_prev_loop1 dp i i1 i2 i3 w exp need_g es01
        else
          let es01 ← es0 + 1#usize
          dhcp.find_prev_loop1 dp i i1 i2 i3 w exp need_g es01
      else ok none) := by
  rw [dhcp.find_prev_loop1]

theorem find_prev_eq (dp : Array U8 32768#usize) (win : dhcp.DpWin) (len : Usize)
    (in_file : Bool) :
    dhcp.find_prev dp win len in_file = (do
      let i ← dhcp.chunk_rem len
      let w ← i + 2#usize
      let i1 ← lift (UScalar.cast .Usize win.g)
      if i1 < w
      then ok none
      else
        let exp ← if len > 255#usize then ok 1#usize else ok 0#usize
        let i2 ← lift (UScalar.cast .U8 w)
        let need_g ← win.g - i2
        if in_file
        then
          if win.f < w then ok none
          else dhcp.find_prev_loop0 dp win.ef win.es win.f win.s w exp need_g 0#usize
        else
          if win.s < w then ok none
          else dhcp.find_prev_loop1 dp win.ef win.es win.f win.s w exp need_g 0#usize) := rfl

theorem find_win_loop_eq (dp : Array U8 32768#usize) (f_cap s_cap need : Usize)
    (split_len : Option Usize) (idx : Usize) :
    dhcp.find_win_loop dp f_cap s_cap need split_len idx = (do
      if idx < 32768#usize
      then
        let gain ← Array.index_usize dp idx
        let sname_used ← idx % 64#usize
        let i ← idx / 64#usize
        let file_used ← i % 128#usize
        let i1 ← idx / 8192#usize
        let es ← i1 % 2#usize
        let ef ← idx / 16384#usize
        if ((gain != 255#u8) && (file_used <= f_cap)) && (sname_used <= s_cap)
        then
          let i2 ← lift (UScalar.cast .Usize gain)
          let i3 ← f_cap - file_used
          let i4 ← s_cap - sname_used
          let total ← dhcp.state_total_gain i2 ef es i3 i4 split_len
          if total >= need
          then ok (some { ef, es, f := file_used, s := sname_used, g := gain })
          else
            let idx1 ← idx + 1#usize
            dhcp.find_win_loop dp f_cap s_cap need split_len idx1
        else
          let idx1 ← idx + 1#usize
          dhcp.find_win_loop dp f_cap s_cap need split_len idx1
      else ok none) := by
  rw [dhcp.find_win_loop]

theorem greedy_fill_loop_eq (options : Slice dhcp.OptionEntry) (rem_f rem_s : Usize)
    (alloc_f alloc_s : Array U8 256#usize) (i : Usize) :
    dhcp.greedy_fill_loop options rem_f rem_s alloc_f alloc_s i = (do
      let i1 := Slice.len options
      if i < i1
      then
        let oe ← Slice.index_usize options i
        let (rem_f1, rem_s1, alloc_f1, alloc_s1) ←
          if oe.code != 52#u8
          then
            do
            let i2 ← Array.index_usize alloc_f i
            let af ← lift (UScalar.cast .Usize i2)
            let i3 ← Array.index_usize alloc_s i
            let as_ ← lift (UScalar.cast .Usize i3)
            let i4 ← dhcp.area_cap af
            let i5 ← dhcp.area_cap as_
            let used ← i4 + i5
            let rem_l ← lift (core.num.Usize.saturating_sub oe.len used)
            let (rem_f2, alloc_f2, rem_l1, moved_empty) ←
              if ((af = 0#usize) && (rem_f >= 2#usize)) && (((rem_l > 0#usize) &&
                (rem_f >= 3#usize)) || ((oe.len = 0#usize) && (¬ ((oe.len =
                0#usize) && ((af >= 2#usize) || (as_ >= 2#usize))))))
              then
                do
                let i6 ← rem_f - 2#usize
                if rem_l <= i6
                then
                  let i7 ← rem_l + 2#usize
                  let i8 ← lift (UScalar.cast .U8 i7)
                  let a ← Array.update alloc_f i i8
                  let rem_f3 ← rem_f - i7
                  let b ←
                    if oe.len = 0#usize
                    then ok true
                    else
                      ok ((oe.len = 0#usize) && ((af >= 2#usize) || (as_ >=
                        2#usize)))
                  ok (rem_f3, a, 0#usize, b)
                else
                  let i7 ← lift (UScalar.cast .U8 rem_f)
                  let a ← Array.update alloc_f i i7
                  let rem_l2 ← rem_l - i6
                  ok (0#usize, a, rem_l2, (oe.len = 0#usize) && ((af >= 2#usize) ||
                    (as_ >= 2#usize)))
              else
                ok (rem_f, alloc_f, rem_l, (oe.len = 0#usize) && ((af >= 2#usize)
                  || (as_ >= 2#usize)))
            let (i6, a) ←
              if ((as_ = 0#usize) && (rem_s >= 2#usize)) && (((rem_l1 > 0#usize) &&
                (rem_s >= 3#usize)) || ((oe.len = 0#usize) && (¬ moved_empty)))
              then
                do
                let i7 ← rem_s - 2#usize
                if rem_l1 <= i7
                then
                  let i8 ← rem_l1 + 2#usize
                  let i9 ← lift (UScalar.cast .U8 i8)
                  let a1 ← Array.update alloc_s i i9
                  let rem_s2 ← rem_s - i8
                  ok (rem_s2, a1)
                else
                  let i8 ← lift (UScalar.cast .U8 rem_s)
                  let a1 ← Array.update alloc_s i i8
                  ok (0#usize, a1)
              else ok (rem_s, alloc_s)
            ok (rem_f2, i6, alloc_f2, a)
          else ok (rem_f, rem_s, alloc_f, alloc_s)
        let i2 ← i + 1#usize
        dhcp.greedy_fill_loop options rem_f1 rem_s1 alloc_f1 alloc_s1 i2
      else ok (alloc_f, alloc_s)) := by
  rw [dhcp.greedy_fill_loop]

theorem expand_long_loop_eq (options : Slice dhcp.OptionEntry) (rem_f rem_s : Usize)
    (alloc_f alloc_s : Array U8 256#usize) (i : Usize) :
    dhcp.expand_long_loop options rem_f rem_s alloc_f alloc_s i = (do
      let i1 := Slice.len options
      if i < i1
      then
        let oe ← Slice.index_usize options i
        if oe.len > 255#usize
        then
          let i2 ← Array.index_usize alloc_f i
          if (rem_f > 0#usize) && (i2 >= 2#u8)
          then
            let i3 ← lift (UScalar.cast .U8 rem_f)
            let i4 ← i2 + i3
            let (_, index_mut_back) ← Array.index_mut_usize alloc_f i
            let i5 ← Array.index_usize alloc_s i
            if (rem_s > 0#usize) && (i5 >= 2#u8)
            then
              let i6 ← lift (UScalar.cast .U8 rem_s)
              let i7 ← i5 + i6
              let a ← Array.update alloc_s i i7
              let i8 ← i + 1#usize
              let a1 := index_mut_back i4
              dhcp.expand_long_loop options 0#usize 0#usize a1 a i8
            else
              let i6 ← i + 1#usize
              let a := index_mut_back i4
              dhcp.expand_long_loop options 0#usize rem_s a alloc_s i6
          else
            let i3 ← Array.index_usize alloc_s i
            if (rem_s > 0#usize) && (i3 >= 2#u8)
            then
              let i4 ← lift (UScalar.cast .U8 rem_s)
              let i5 ← i3 + i4
              let a ← Array.update alloc_s i i5
              let i6 ← i + 1#usize
              dhcp.expand_long_loop options rem_f 0#usize alloc_f a i6
            else
              let i4 ← i + 1#usize
              dhcp.expand_long_loop options rem_f rem_s alloc_f alloc_s i4
        else
          let i2 ← i + 1#usize
          dhcp.expand_long_loop options rem_f rem_s alloc_f alloc_s i2
      else ok (rem_f, rem_s, alloc_f, alloc_s)) := by
  rw [dhcp.expand_long_loop]

theorem try_pack_with_skip_loop_eq (options : Slice dhcp.OptionEntry)
    (skip f_cap s_cap : Usize) (alloc_f alloc_s : Array U8 256#usize)
    (dp next : Array U8 32768#usize) (cur : dhcp.DpWin) (i : Usize) :
    dhcp.try_pack_with_skip_loop options skip f_cap s_cap alloc_f alloc_s dp next cur i = (do
      if i > 0#usize
      then
        let i1 ← i - 1#usize
        let oe ← Slice.index_usize options i1
        if (i1 = skip) || (oe.code = 52#u8)
        then
          dhcp.try_pack_with_skip_loop options skip f_cap s_cap alloc_f alloc_s dp next cur i1
        else
          let (dp1, next1) ← dhcp.dp_prefix options skip i1 f_cap s_cap dp next
          let i2 ← dhcp.dp_idx cur.ef cur.es cur.f cur.s
          let stay ← Array.index_usize dp1 i2
          if (stay != 255#u8) && (stay >= cur.g)
          then
            dhcp.try_pack_with_skip_loop options skip f_cap s_cap alloc_f alloc_s
              dp1 next1 cur i1
          else
            let i3 ← dhcp.chunk_rem oe.len
            let w ← i3 + 2#usize
            let o ← dhcp.find_prev dp1 cur oe.len true
            match o with
            | none =>
              let o1 ← dhcp.find_prev dp1 cur oe.len false
              match o1 with
              | none =>
                dhcp.try_pack_with_skip_loop options skip f_cap s_cap alloc_f
                  alloc_s dp1 next1 cur i1
              | some prev =>
                let i4 ← lift (UScalar.cast .U8 w)
                let a ← Array.update alloc_s i1 i4
                dhcp.try_pack_with_skip_loop options skip f_cap s_cap alloc_f a dp1
                  next1 prev i1
            | some prev =>
              let i4 ← lift (UScalar.cast .U8 w)
              let a ← Array.update alloc_f i1 i4
              dhcp.try_pack_with_skip_loop options skip f_cap s_cap a alloc_s dp1
                next1 prev i1
      else ok (alloc_f, alloc_s)) := by
  rw [dhcp.try_pack_with_skip_loop]
  by_cases h0 : i > 0#usize
  · simp only [h0, ↓reduceIte]
    congr 1
  · simp only [h0, ↓reduceIte]

end DhcpEncode
