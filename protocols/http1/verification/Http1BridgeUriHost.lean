import Http1BridgeUriMirror
import Http1BridgeStartVersion

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

def ofPieces (p : http1.uri.Pieces) : PSt :=
  ⟨p.«at».val, p.count.val, p.compressed, p.«open», p.done, p.refused⟩

theorem at16_inside {l : List U8} {i : Nat} {b : U8}
    (h : at16 l i = UScalar.cast .U16 b) : i < l.length := by
  by_contra hn
  rw [at16_ge _ _ (by omega)] at h
  exact cast16_ne_256 b h.symm

theorem at16_eq_get (l : List U8) (i : Nat) (b : U8) :
    at16 l i = UScalar.cast .U16 b ↔ (specBytes l)[i]? = some (specByte b) := by
  rw [at16_eq_head]
  simp only [specBytes, List.map_drop, List.head?_drop]

theorem scanIpvFuture_len_cons (v : Http1Spec.Byte) (s : Bytes) :
    (scanIpvFuture (v :: s)).map (fun p => p.1.length) =
      if v == 0x76 || v == 0x56 then
        let n := (s.takeWhile isHexdig).length
        if n = 0 ∨ s[n]? ≠ some bDot then none
        else
          let m := ((s.drop (n + 1)).takeWhile isIpvFutureChar).length
          if m = 0 then none else some (n + 2 + m)
      else none := by
  have hg : s[(s.takeWhile isHexdig).length]? = (s.dropWhile isHexdig).head? := by
    rw [← List.head?_drop, drop_takeWhile_length]
  have ht : s.drop ((s.takeWhile isHexdig).length + 1) =
      (s.dropWhile isHexdig).drop 1 := by
    rw [← List.drop_drop, drop_takeWhile_length]
  dsimp only
  rw [hg, ht]
  cases hd : s.dropWhile isHexdig with
  | nil => simp [scanIpvFuture, hd]
  | cons d r =>
    by_cases hv : (v == 0x76 || v == 0x56) = true
    · by_cases hn : (s.takeWhile isHexdig).length = 0
      · have hz : s.takeWhile isHexdig = [] := List.eq_nil_of_length_eq_zero hn
        simp [scanIpvFuture, hd, hv, hz]
      · by_cases hdot : d = bDot
        · by_cases hm : (r.takeWhile isIpvFutureChar).length = 0
          · have hz : r.takeWhile isIpvFutureChar = [] := List.eq_nil_of_length_eq_zero hm
            simp [scanIpvFuture, hd, hv, hn, hdot, hz]
          · have hzn : s.takeWhile isHexdig ≠ [] := fun h => hn (by simp [h])
            have hzm : r.takeWhile isIpvFutureChar ≠ [] := fun h => hm (by simp [h])
            simp [scanIpvFuture, hd, hv, hn, hdot, hm, hzn, hzm,
              Nat.add_comm, Nat.add_left_comm]
        · simp [scanIpvFuture, hd, hv, hn, hdot]
    · simp [scanIpvFuture, hv]

theorem ipv_future_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.ipv_future bytes frm = ok r ∧
      r.map (·.val) = (scanIpvFuture (sbFrom bytes frm)).map (fun p => frm.val + p.1.length) := by
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  unfold http1.uri.ipv_future
  simp only [at_eq, lift, bind_ok]
  by_cases hv : at16 bytes.val frm.val = UScalar.cast .U16 118#u8 ∨
      at16 bytes.val frm.val = UScalar.cast .U16 86#u8
  · have hi : frm.val < bytes.val.length := hv.elim at16_inside at16_inside
    have hfrm1 : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
      wadd_val _ _ (by simp; omega)
    have hfirst : ¬ ((at16 bytes.val frm.val != UScalar.cast .U16 118#u8) &&
        (at16 bytes.val frm.val != UScalar.cast .U16 86#u8)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact fun h => hv.elim h.1 h.2
    rw [if_f hfirst]
    obtain ⟨dot, hdot, hdotv⟩ := hex_run_spec bytes (core.num.Usize.wrapping_add frm 1#usize)
    rw [hdot]
    simp only [bind_ok]
    rw [hfrm1] at hdotv
    let s := specBytes (bytes.val.drop (frm.val + 1))
    let n := (s.takeWhile isHexdig).length
    have hdn : dot.val = frm.val + 1 + n := hdotv
    have hneq : (dot = core.num.Usize.wrapping_add frm 1#usize) ↔ n = 0 := by
      constructor
      · intro h; have := congrArg UScalar.val h; rw [hfrm1, hdn] at this; omega
      · intro h; apply UScalar.eq_of_val_eq; rw [hfrm1, hdn]; omega
    have hsb : sbFrom bytes frm = specByte bytes.val[frm.val] :: s := Ip.drop_lt _ _ hi
    have hsv : (specByte bytes.val[frm.val] == 0x76 ||
        specByte bytes.val[frm.val] == 0x56) = true := by
      rcases hv with h | h
      · have h' : (sbFrom bytes frm).head? = some (0x76 : UInt8) :=
          (at16_eq_head _ _ _).mp h
        rw [hsb] at h'
        simp only [List.head?_cons, Option.some.injEq] at h'
        simp [h']
      · have h' : (sbFrom bytes frm).head? = some (0x56 : UInt8) :=
          (at16_eq_head _ _ _).mp h
        rw [hsb] at h'
        simp only [List.head?_cons, Option.some.injEq] at h'
        simp [h']
    have hdoteq : (at16 bytes.val dot.val = UScalar.cast .U16 46#u8) ↔ s[n]? = some bDot := by
      rw [at16_eq_get, hdn]
      simp only [s, ← specBytes_drop', List.getElem?_drop]
      rfl
    have hscan : (scanIpvFuture (sbFrom bytes frm)).map (fun p => frm.val + p.1.length) =
        (if n = 0 ∨ s[n]? ≠ some bDot then none else
          let m := ((s.drop (n + 1)).takeWhile isIpvFutureChar).length
          if m = 0 then none else some (n + 2 + m)).map (frm.val + ·) := by
      rw [hsb]
      calc
        _ = ((scanIpvFuture (specByte bytes.val[frm.val] :: s)).map
            (fun p => p.1.length)).map (frm.val + ·) := by rw [Option.map_map]; rfl
        _ = _ := by rw [scanIpvFuture_len_cons, if_t hsv]
    rw [hscan]
    by_cases hbad : n = 0 ∨ s[n]? ≠ some bDot
    · have hbad' : (decide (dot = core.num.Usize.wrapping_add frm 1#usize) ||
          (at16 bytes.val dot.val != UScalar.cast .U16 46#u8)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
        exact hbad.elim (fun h => Or.inl (hneq.mpr h))
          (fun h => Or.inr (fun hx => h (hdoteq.mp hx)))
      rw [if_t hbad']
      exact ⟨none, rfl, by simp only [hbad, ↓reduceIte, Option.map_none]⟩
    · have hbad' : ¬ (decide (dot = core.num.Usize.wrapping_add frm 1#usize) ||
          (at16 bytes.val dot.val != UScalar.cast .U16 46#u8)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at *
        exact ⟨fun h => hbad.1 (hneq.mp h), fun h => h ((hdoteq.mpr (by simpa using hbad.2)))⟩
      rw [if_f hbad']
      have hgood : n ≠ 0 ∧ s[n]? = some bDot := by simpa only [not_or, not_not] using hbad
      have hdinside := at16_inside (hdoteq.mpr hgood.2)
      have hd1 : (core.num.Usize.wrapping_add dot 1#usize).val = dot.val + 1 :=
        wadd_val _ _ (by simp; omega)
      obtain ⟨e, he, hev⟩ := future_run_spec bytes (core.num.Usize.wrapping_add dot 1#usize)
      rw [he]
      simp only [bind_ok]
      have hrest : specBytes (bytes.val.drop (core.num.Usize.wrapping_add dot 1#usize).val) =
          s.drop (n + 1) := by
        rw [hd1, hdn]
        simpa only [s, Nat.add_assoc] using Ip.drop_add bytes.val (frm.val + 1) (n + 1)
      rw [hrest, hd1] at hev
      have heq : (e = core.num.Usize.wrapping_add dot 1#usize) ↔
          ((s.drop (n + 1)).takeWhile isIpvFutureChar).length = 0 := by
        constructor
        · intro h; have := congrArg UScalar.val h; rw [hd1, hev] at this; omega
        · intro h; apply UScalar.eq_of_val_eq; rw [hd1, hev]; omega
      by_cases hm : ((s.drop (n + 1)).takeWhile isIpvFutureChar).length = 0
      · rw [if_t (heq.mpr hm)]
        exact ⟨none, rfl, by simp only [hbad, hm, ↓reduceIte, Option.map_none]⟩
      · rw [if_f (fun h => hm (heq.mp h))]
        refine ⟨some e, rfl, ?_⟩
        simp only [hbad, hm, ↓reduceIte, Option.map_some]
        rw [hev, hdn]
        congr 1
        omega
  · have hfirst : ((at16 bytes.val frm.val != UScalar.cast .U16 118#u8) &&
        (at16 bytes.val frm.val != UScalar.cast .U16 86#u8)) = true := by
      simpa only [Bool.and_eq_true, bne_iff_ne, not_or] using hv
    rw [if_t hfirst]
    refine ⟨none, rfl, ?_⟩
    have hscan : scanIpvFuture (sbFrom bytes frm) = none := by
      cases hs : sbFrom bytes frm with
      | nil => rfl
      | cons b s =>
        have hb : ¬ (b == 0x76 || b == 0x56) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]
          intro hx
          apply hv
          rcases hx with hx | hx
          · left
            apply (at16_eq_head _ _ _).mpr
            change (sbFrom bytes frm).head? = some (0x76 : UInt8)
            rw [hs, hx]
            rfl
          · right
            apply (at16_eq_head _ _ _).mpr
            change (sbFrom bytes frm).head? = some (0x56 : UInt8)
            rw [hs, hx]
            rfl
        simp [scanIpvFuture, hb]
    simp only [hscan, Option.map_none]

theorem piece_spec (bytes : Slice U8) (st : http1.uri.Pieces) (hc : st.count.val < 9) :
    ∃ r, http1.uri.piece bytes st = ok r ∧
      ofPieces r = pieceM (specBytes bytes.val) (ofPieces st) := by
  obtain ⟨e, he, hev⟩ := hex_run_spec bytes st.«at»
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  have hsmall : 11 ≤ Usize.max := by have := usize_max_ge; omega
  let n := ((specBytes bytes.val).drop st.«at».val |>.takeWhile isHexdig).length
  have hen : e.val = st.«at».val + n := by
    simpa only [n, specBytes_drop'] using hev
  have hd : (core.num.Usize.wrapping_sub e st.«at»).val = n := by
    rw [wsub_val _ _ (by omega), hen]
    omega
  have hc1 : (core.num.Usize.wrapping_add st.count 1#usize).val = st.count.val + 1 :=
    wadd_val _ _ (by simp; omega)
  have hc2 : (core.num.Usize.wrapping_add st.count 2#usize).val = st.count.val + 2 :=
    wadd_val _ _ (by simp; omega)
  have hz : (core.num.Usize.wrapping_sub e st.«at» = 0#usize) ↔ n = 0 := by
    constructor
    · intro h; have := congrArg UScalar.val h; simpa [hd] using this
    · intro h; apply UScalar.eq_of_val_eq; simp [hd, h]
  have hfour : (core.num.Usize.wrapping_sub e st.«at» > 4#usize) ↔ n > 4 := by
    change 4 < _ ↔ _
    rw [hd]
  unfold http1.uri.piece
  simp only [he, lift, bind_ok, at_eq]
  by_cases hzero : n = 0
  · rw [if_t (hz.mpr hzero)]
    refine ⟨_, rfl, ?_⟩
    simp_all [pieceM, ofPieces, n]
  · rw [if_f (fun h => hzero (hz.mp h))]
    by_cases hdot : at16 bytes.val e.val = UScalar.cast .U16 46#u8
    · rw [if_t hdot]
      obtain ⟨r, hr, hrv⟩ := ipv4_address_spec bytes st.«at»
      rw [hr]
      simp only [bind_ok]
      have hdot' : (specBytes bytes.val)[st.«at».val + n]? = some bDot := by
        rw [← hen]
        exact (at16_eq_get _ _ _).mp hdot
      rcases end_cases hrv with ⟨rfl, hn⟩ | ⟨a, k, rfl, hn, hav⟩
      · refine ⟨_, rfl, ?_⟩
        simp_all [pieceM, ofPieces, n, specBytes_drop']
      · refine ⟨_, rfl, ?_⟩
        simp_all [pieceM, ofPieces, n, specBytes_drop']
    · rw [if_f hdot]
      have hdot' : (specBytes bytes.val)[st.«at».val + n]? ≠ some bDot := by
        rw [← hen]
        exact fun h => hdot ((at16_eq_get _ _ 46#u8).mpr h)
      by_cases hlong : n > 4
      · rw [if_t (hfour.mpr hlong)]
        refine ⟨_, rfl, ?_⟩
        simp_all [pieceM, ofPieces, n]
      · rw [if_f (fun h => hlong (hfour.mp h))]
        by_cases hcolon : at16 bytes.val e.val = UScalar.cast .U16 58#u8
        · have hi := at16_inside hcolon
          have he1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
            wadd_val _ _ (by simp; omega)
          have hcolon' : (specBytes bytes.val)[st.«at».val + n]? = some bColon := by
            rw [← hen]
            exact (at16_eq_get _ _ _).mp hcolon
          simp only [hcolon, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, he1]
          by_cases hcolon2 : at16 bytes.val (e.val + 1) = UScalar.cast .U16 58#u8
          · rw [if_t hcolon2]
            have hi2 := at16_inside hcolon2
            have he2 : (core.num.Usize.wrapping_add e 2#usize).val = e.val + 2 :=
              wadd_val _ _ (by simp; omega)
            have hcolon2' : (specBytes bytes.val)[st.«at».val + n + 1]? = some bColon := by
              rw [← hen]
              exact (at16_eq_get _ _ _).mp hcolon2
            refine ⟨_, rfl, ?_⟩
            simp_all [pieceM, ofPieces, n]
          · rw [if_f hcolon2]
            have hcolon2' : (specBytes bytes.val)[st.«at».val + n + 1]? ≠ some bColon := by
              rw [← hen]
              exact fun h => hcolon2 ((at16_eq_get _ _ 58#u8).mpr h)
            refine ⟨_, rfl, ?_⟩
            simp_all [pieceM, ofPieces, n]
        · have hcolon' : (specBytes bytes.val)[st.«at».val + n]? ≠ some bColon := by
            rw [← hen]
            exact fun h => hcolon ((at16_eq_get _ _ 58#u8).mpr h)
          have hne : (at16 bytes.val e.val != UScalar.cast .U16 58#u8) = true := by
            simpa only [bne_iff_ne] using hcolon
          rw [if_t hne]
          refine ⟨_, rfl, ?_⟩
          simp_all [pieceM, ofPieces, n]

def PSt.shift (k : Nat) (st : PSt) : PSt := { st with pos := k + st.pos }

theorem pieceM_progress (s : Bytes) (st : PSt) :
    (pieceM s st).done = true ∨ st.count < (pieceM s st).count := by
  unfold pieceM
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · split <;> exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split <;> exact Or.inr (by simp)

theorem piecesM_stopped (s : Bytes) (n : Nat) (st : PSt)
    (h : (!st.done && decide (st.count < 9)) = false) : piecesM s n st = st := by
  cases n with
  | zero => rfl
  | succ n => simp only [piecesM, h, Bool.false_eq_true, ↓reduceIte]

theorem ipv6_loops_spec (bytes : Slice U8) :
    ∀ (n : Nat) (st : http1.uri.Pieces), 9 - st.count.val ≤ n →
      ∀ fuel, n < fuel →
      ∃ r : http1.uri.Pieces,
        http1.uri.ipv6_address_loop0 bytes st =
          ok (r.«at», r.count, r.compressed, r.done, r.refused) ∧
        http1.uri.ipv6_address_loop1 bytes st =
          ok (r.«at», r.count, r.compressed, r.done, r.refused) ∧
        ofPieces r = piecesM (specBytes bytes.val) fuel (ofPieces st) := by
  intro n
  induction n with
  | zero =>
    intro st hn fuel hf
    have hc : ¬ st.count < 9#usize := by change ¬ st.count.val < 9; omega
    refine ⟨st, ?_, ?_, ?_⟩
    · rw [http1.uri.ipv6_address_loop0]
      simp only [hc, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · rw [http1.uri.ipv6_address_loop1]
      simp only [hc, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · symm
      apply piecesM_stopped
      simp only [ofPieces, show ¬ st.count.val < 9 by omega, decide_false, Bool.and_false]
  | succ n ih =>
    intro st hn fuel hf
    by_cases ha : (!st.done && decide (st.count < 9#usize)) = true
    · have hc : st.count.val < 9 := by
        have h : !st.done = true ∧ st.count < 9#usize := by simpa using ha
        exact h.2
      obtain ⟨next, hp, hv⟩ := piece_spec bytes st hc
      have hr : next.done = true ∨ st.count.val < next.count.val := by
        have h := pieceM_progress (specBytes bytes.val) (ofPieces st)
        rw [← hv] at h
        exact h
      have hnext (hd : next.done = true) : ∀ m, http1.uri.ipv6_address_loop0 bytes next =
            ok (next.«at», next.count, next.compressed, next.done, next.refused) ∧
          http1.uri.ipv6_address_loop1 bytes next =
            ok (next.«at», next.count, next.compressed, next.done, next.refused) ∧
          ofPieces next = piecesM (specBytes bytes.val) m (ofPieces next) := by
        intro m
        refine ⟨?_, ?_, ?_⟩
        · rw [http1.uri.ipv6_address_loop0]
          simp [hd]
        · rw [http1.uri.ipv6_address_loop1]
          simp [hd]
        · symm
          apply piecesM_stopped
          simp only [ofPieces, hd, Bool.not_true, Bool.false_and]
      cases fuel with
      | zero => omega
      | succ m =>
        rcases hr with hd | hcount
        · obtain ⟨h0, h1, hm⟩ := hnext hd m
          refine ⟨next, ?_, ?_, ?_⟩
          · rw [http1.uri.ipv6_address_loop0]
            simpa only [Bool.decide_coe, decide_not, ha, ↓reduceIte, hp, bind_ok] using h0
          · rw [http1.uri.ipv6_address_loop1]
            simpa only [Bool.decide_coe, decide_not, ha, ↓reduceIte, hp, bind_ok] using h1
          · rw [piecesM]
            have ha' : (! (ofPieces st).done && decide ((ofPieces st).count < 9)) = true := ha
            rw [if_t ha', ← hv, ← hm]
        · obtain ⟨r, h0, h1, hm⟩ := ih next (by omega) m (by omega)
          refine ⟨r, ?_, ?_, ?_⟩
          · rw [http1.uri.ipv6_address_loop0]
            simpa only [Bool.decide_coe, decide_not, ha, ↓reduceIte, hp, bind_ok] using h0
          · rw [http1.uri.ipv6_address_loop1]
            simpa only [Bool.decide_coe, decide_not, ha, ↓reduceIte, hp, bind_ok] using h1
          · rw [piecesM]
            have ha' : (! (ofPieces st).done && decide ((ofPieces st).count < 9)) = true := ha
            rw [if_t ha', ← hv, ← hm]
    · have haf : (!st.done && decide (st.count < 9#usize)) = false := by
        simpa only [Bool.eq_false_iff] using ha
      refine ⟨st, ?_, ?_, ?_⟩
      · rw [http1.uri.ipv6_address_loop0]
        simp only [decide_not, Bool.decide_coe, haf, Bool.false_eq_true, ↓reduceIte]
      · rw [http1.uri.ipv6_address_loop1]
        simp only [decide_not, Bool.decide_coe, haf, Bool.false_eq_true, ↓reduceIte]
      · symm
        exact piecesM_stopped _ _ _ haf

theorem pieceM_shift (s : Bytes) (k : Nat) (st : PSt) :
    pieceM s (st.shift k) = (pieceM (s.drop k) st).shift k := by
  have hsub (a b c : Nat) : a + (b + c) - (a + b) = c := by omega
  simp only [pieceM, PSt.shift, List.drop_drop, List.getElem?_drop, Nat.add_assoc,
    hsub, Nat.add_sub_cancel_left]
  split_ifs <;> simp_all
  all_goals split <;> simp_all

theorem piecesM_shift (s : Bytes) (k n : Nat) (st : PSt) :
    piecesM s n (st.shift k) = (piecesM (s.drop k) n st).shift k := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [piecesM]
    change (if !st.done && decide (st.count < 9) then _ else _) = _
    split
    · rw [pieceM_shift, ih]
    · rfl

def ipv6Finish (st : PSt) : Option Nat :=
  if st.refused || !st.done then none
  else if st.compressed then (if st.count > 7 then none else some st.pos)
  else if st.count ≠ 8 then none else some st.pos

theorem ipv6Finish_shift (st : PSt) (k : Nat) :
    ipv6Finish (st.shift k) = (ipv6Finish st).map (k + ·) := by
  unfold ipv6Finish PSt.shift
  split_ifs <;> rfl

theorem ipv6_finish_spec (st : http1.uri.Pieces) :
    ∃ r : Option Usize,
      (if st.refused || !st.done then ok none
       else if st.compressed then (if st.count > 7#usize then ok none else ok (some st.«at»))
       else if st.count ≠ 8#usize then ok none else ok (some st.«at»)) = ok r ∧
      r.map (·.val) = ipv6Finish (ofPieces st) := by
  unfold ipv6Finish ofPieces
  have hc7 : (st.count > 7#usize) ↔ st.count.val > 7 := by rfl
  have hc8 : (st.count = 8#usize) ↔ st.count.val = 8 := by
    constructor
    · intro h; simpa using congrArg UScalar.val h
    · intro h; apply UScalar.eq_of_val_eq; simpa using h
  simp only [ne_eq, hc7, hc8]
  split_ifs <;> first | exact ⟨none, rfl, rfl⟩ | exact ⟨some st.«at», rfl, rfl⟩

theorem ipv6_address_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.ipv6_address bytes frm = ok r ∧
      r.map (·.val) = (ipv6Len (sbFrom bytes frm)).map (frm.val + ·) := by
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  have hget (i : Nat) : at16 bytes.val (frm.val + i) = UScalar.cast .U16 58#u8 ↔
      (sbFrom bytes frm)[i]? = some bColon := by
    rw [at16_eq_get]
    simp only [sbFrom, ← specBytes_drop', List.getElem?_drop]
    rfl
  unfold http1.uri.ipv6_address
  simp only [at_eq, lift, bind_ok]
  by_cases hc : at16 bytes.val frm.val = UScalar.cast .U16 58#u8
  · rw [if_t hc]
    have hi := at16_inside hc
    have h1 : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
      wadd_val _ _ (by simp; omega)
    rw [h1]
    have hc0 : (sbFrom bytes frm)[0]? = some bColon := by
      apply (hget 0).mp
      simpa only [Nat.add_zero] using hc
    by_cases hc1 : at16 bytes.val (frm.val + 1) = UScalar.cast .U16 58#u8
    · have hne : ¬ (at16 bytes.val (frm.val + 1) != UScalar.cast .U16 58#u8) = true := by
        simp only [bne_iff_ne, not_not]
        exact hc1
      rw [if_f hne]
      have hi1 := at16_inside hc1
      have h2 : (core.num.Usize.wrapping_add frm 2#usize).val = frm.val + 2 :=
        wadd_val _ _ (by simp; omega)
      let start : http1.uri.Pieces :=
        ⟨core.num.Usize.wrapping_add frm 2#usize, 0#usize, true, true, false, false⟩
      obtain ⟨st, hs0, _, hsv⟩ := ipv6_loops_spec bytes 9 start (by simp [start]) 10 (by decide)
      rw [hs0]
      simp only [bind_ok, decide_not, Bool.decide_coe, bne_iff_ne]
      obtain ⟨r, hr, hrv⟩ := ipv6_finish_spec st
      refine ⟨r, hr, ?_⟩
      have hstart : ofPieces start = (⟨2, 0, true, true, false, false⟩ : PSt).shift frm.val := by
        simp only [start, ofPieces, h2, PSt.shift]
        rfl
      rw [hrv, hsv, hstart, piecesM_shift, ipv6Finish_shift]
      congr 1
      simp only [ipv6Len, ipv6Start, hc0, (hget 1).mp hc1, ↓reduceIte]
      simp only [ipv6Finish, specBytes_drop']
    · have hne : (at16 bytes.val (frm.val + 1) != UScalar.cast .U16 58#u8) = true := by
        simpa only [bne_iff_ne] using hc1
      rw [if_t hne]
      refine ⟨none, rfl, ?_⟩
      have hn : (sbFrom bytes frm)[1]? ≠ some bColon := fun h => hc1 ((hget 1).mpr h)
      simp only [ipv6Len, ipv6Start, hc0, hn, ↓reduceIte, Option.map_none]
  · rw [if_f hc]
    let start : http1.uri.Pieces := ⟨frm, 0#usize, false, false, false, false⟩
    obtain ⟨st, _, hs1, hsv⟩ := ipv6_loops_spec bytes 9 start (by simp [start]) 10 (by decide)
    rw [hs1]
    simp only [bind_ok, decide_not, Bool.decide_coe, bne_iff_ne]
    obtain ⟨r, hr, hrv⟩ := ipv6_finish_spec st
    refine ⟨r, hr, ?_⟩
    have hstart : ofPieces start = (⟨0, 0, false, false, false, false⟩ : PSt).shift frm.val := by
      simp only [start, ofPieces, PSt.shift, Nat.add_zero]
      rfl
    rw [hrv, hsv, hstart, piecesM_shift, ipv6Finish_shift]
    congr 1
    have hn : (sbFrom bytes frm)[0]? ≠ some bColon := by
      intro h
      apply hc
      simpa only [Nat.add_zero] using (hget 0).mpr h
    simp only [ipv6Len, ipv6Start, hn, ↓reduceIte]
    simp only [ipv6Finish, specBytes_drop']

#print axioms at16_inside
#print axioms at16_eq_get
#print axioms scanIpvFuture_len_cons
#print axioms ipv_future_spec
#print axioms piece_spec
#print axioms pieceM_progress
#print axioms piecesM_stopped
#print axioms ipv6_loops_spec
#print axioms pieceM_shift
#print axioms piecesM_shift
#print axioms ipv6Finish_shift
#print axioms ipv6_finish_spec
#print axioms ipv6_address_spec

end Http1Bridge
