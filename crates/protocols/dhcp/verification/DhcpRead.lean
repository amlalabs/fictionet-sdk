import DhcpArea
import DhcpSpecFacts

/-! # What the scan of an option area reads, in the spec's terms

`feed_scan`: feeding an option area's octets to `Area` from a code ends in
the phase that names how the spec's `scan` (RFC 2132 §2, RFC 2131 §4.1)
stopped, and, unless an option ran past the area, with options 52 and 53
holding the spec's joined values (`collect`, RFC 3396 §7) after whatever
they held before. `Canon j o` says a `Joined` holds the joined value `o`:
seen exactly when an instance came, the length counted up to 2, and the
first octet. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_dhcp CodecInputProofs DhcpArea DhcpSpecFacts

namespace DhcpRead

/-- A wire octet as the spec's `UInt8`. -/
def ofW (x : U8) : UInt8 := ⟨x.bv⟩

/-- A spec octet as a wire octet. -/
def toW (x : UInt8) : U8 := ⟨x.toBitVec⟩

@[simp] theorem toW_ofW (x : U8) : toW (ofW x) = x := rfl

@[simp] theorem ofW_toW (x : UInt8) : ofW (toW x) = x := rfl

theorem ofW_toNat (x : U8) : (ofW x).toNat = x.val := rfl

theorem ofW_eq (x : U8) (n : UInt8) : ofW x = n ↔ x = toW n :=
  ⟨fun h => by rw [← h]; rfl, fun h => by rw [h]; rfl⟩

theorem ofW_zero (x : U8) : ofW x = 0 ↔ x = 0#u8 := by
  rw [ofW_eq]; rfl

theorem ofW_end (x : U8) : ofW x = 255 ↔ x = 255#u8 := by
  rw [ofW_eq]; rfl

theorem ofW_code (x : U8) (c : Nat) (hc : c < 256) :
    ofW x = UInt8.ofNat c ↔ x.val = c := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    rw [ofW_toNat] at this
    simpa [Nat.mod_eq_of_lt hc] using this
  · intro h
    apply UInt8.toNat_inj.mp
    rw [ofW_toNat, h]
    simp [Nat.mod_eq_of_lt hc]

/-- `j` holds the joined value `o`. -/
def Canon (j : dhcp.Joined) (o : Option Dhcp.Bytes) : Prop :=
  j.seen = o.isSome ∧ j.len.val = min (o.getD []).length 2 ∧
    ∀ x w, o = some (x :: w) → j.first = toW x

theorem canon_none : Canon dhcp.Joined.NONE none := by
  refine ⟨by simp [dhcp.Joined.NONE], by simp [dhcp.Joined.NONE], fun _ _ h => by cases h⟩

/-- What an instance of the code does to its joined value: it is marked
seen, and its octets are added. -/
def instM (j : dhcp.Joined) : List U8 → dhcp.Joined
  | [] => { j with seen := true }
  | h :: t => addJ { j with seen := true } h (t.length + 1)

theorem canon_inst (j : dhcp.Joined) (o : Option Dhcp.Bytes) (v : List U8) (h : Canon j o) :
    Canon (instM j v) (joinO o (some (v.map ofW))) := by
  obtain ⟨hs, hl, hf⟩ := h
  cases v with
  | nil =>
    refine ⟨by cases o <;> rfl, ?_, ?_⟩
    · cases o <;> simpa [instM] using hl
    · intro x w hw
      cases o with
      | none => simp at hw
      | some a => simp at hw; exact hf x w (by simp [hw])
  | cons y t =>
    have hlen := u8_lt j.len
    refine ⟨by cases o <;> rfl, ?_, ?_⟩
    · simp only [instM, addJ_len]
      cases o with
      | none => simp at hl ⊢; omega
      | some a => simp at hl ⊢; omega
    · intro x w hw
      simp only [instM, addJ]
      cases o with
      | none =>
        simp at hw
        have h0 : j.len = 0#u8 := by
          apply UScalar.eq_of_val_eq; simpa using hl
        simp [h0, ← hw.1]
      | some a =>
        cases a with
        | nil =>
          simp at hw
          have h0 : j.len = 0#u8 := by
            apply UScalar.eq_of_val_eq; simpa using hl
          simp [h0, ← hw.1]
        | cons z u =>
          simp at hw
          have hne : j.len ≠ 0#u8 := by
            intro h0
            have := congrArg UScalar.val h0
            simp at hl this
            omega
          simp [hne, hf z u rfl, hw.1]

/-- How the scan stopped, named by the phase the parser ended in. -/
def StopIs (p : dhcp.Phase) : Dhcp.ScanStop → Prop
  | .ended _ => p = .Ended
  | .unterminated => p = .Code
  | .overrun => p = .Length ∨ p = .Value

theorem codeM_marks (s : dhcp.Area) (x : U8) (h0 : x ≠ 0#u8) (h255 : x ≠ 255#u8) :
    codeM s x =
      { s with
        phase := dhcp.Phase.Length
        code := x
        overload := (if x = 52#u8 then instM s.overload [] else s.overload)
        kind := (if x = 53#u8 then instM s.kind [] else s.kind) } := by
  simp [codeM, h0, h255, instM]

/-- The joined value an instance `(c, v)` leaves for code `k`. -/
theorem collect_inst (c k : UInt8) (v : Dhcp.Bytes) (rest : List (UInt8 × Dhcp.Bytes))
    (o : Option Dhcp.Bytes) :
    joinO o (Dhcp.collect ((c, v) :: rest) k) =
      joinO (if c = k then joinO o (some v) else o) (Dhcp.collect rest k) := by
  rw [collect_cons]
  split <;> simp [joinO_assoc]

theorem feed_scan (n : Nat) : ∀ (l : List U8), l.length ≤ n →
    ∀ (s : dhcp.Area) (o52 o53 : Option Dhcp.Bytes),
    s.phase = .Code → Inv s → Canon s.overload o52 → Canon s.kind o53 →
    StopIs (feed fullM byteM s l).1.phase (Dhcp.scan (l.map ofW)).stop ∧
    ((Dhcp.scan (l.map ofW)).stop ≠ .overrun →
      Canon (feed fullM byteM s l).1.overload (joinO o52 (Dhcp.collect (Dhcp.scan (l.map ofW)).insts 52)) ∧
      Canon (feed fullM byteM s l).1.kind (joinO o53 (Dhcp.collect (Dhcp.scan (l.map ofW)).insts 53))) := by
  induction n with
  | zero =>
    intro l hl s o52 o53 hp _ h52 h53
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [feed, scan_nil, StopIs, hp, h52, h53]
  | succ n ih =>
    intro l hl s o52 o53 hp hs h52 h53
    cases l with
    | nil => simp [feed, scan_nil, StopIs, hp, h52, h53]
    | cons x rest =>
      have hf : fullM s = false := fullM_false (by rw [hp]; simp)
      by_cases h0 : x = 0#u8
      · -- A pad.
        have hx : ofW x = 0 := (ofW_zero x).mpr h0
        rw [List.map_cons, hx, scan_pad, feed, hf]
        simp only [Bool.false_eq_true, ↓reduceIte, byteM, hp, codeM, h0]
        exact ih rest (by simp at hl; omega) s o52 o53 hp hs h52 h53
      by_cases h255 : x = 255#u8
      · -- 'end'.
        have hx : ofW x = 255 := (ofW_end x).mpr h255
        rw [List.map_cons, hx, scan_end, feed, hf]
        simp only [Bool.false_eq_true, ↓reduceIte, byteM, hp, codeM, h255]
        rw [feed_full _ _ _ _ (by simp [fullM])]
        simp [StopIs, h52, h53]
      have hx0 : ofW x ≠ 0 := fun h => h0 ((ofW_zero x).mp h)
      have hx255 : ofW x ≠ 255 := fun h => h255 ((ofW_end x).mp h)
      let s1 := codeM s x
      have hs1 : s1.phase = .Length := by simp [s1, codeM, h0, h255]
      have hf1 : fullM s1 = false := fullM_false (by rw [hs1]; simp)
      cases rest with
      | nil =>
        rw [List.map_cons, List.map_nil, scan_cut _ hx0 hx255, feed, hf]
        simp only [Bool.false_eq_true, ↓reduceIte, byteM, hp]
        simp [feed, StopIs, hs1, s1]
      | cons y data =>
        rw [List.map_cons, List.map_cons, scan_option _ _ _ hx0 hx255, feed, hf]
        simp only [Bool.false_eq_true, ↓reduceIte, byteM, hp]
        rw [feed, hf1]
        have hs1' : (codeM s x).phase = .Length := hs1
        simp only [Bool.false_eq_true, ↓reduceIte, byteM, hs1']
        let s2 := lengthM s1 y
        rw [show lengthM (codeM s x) y = s2 from rfl]
        have hleft : s2.left.val = y.val := by simp [s2, lengthM]
        have hy : (ofW y).toNat = y.val := ofW_toNat y
        rw [hy, List.length_map]
        -- What code `x` does to the two joined values.
        have c52 : Canon s2.overload (if ofW x = 52 then joinO o52 (some []) else o52) := by
          by_cases hc : x = 52#u8
          · have hx : ofW x = 52 := (ofW_eq x 52).mpr hc
            have e : s2.overload = instM s.overload [] := by
              simp [s2, lengthM, s1, codeM_marks s x h0 h255, hc]
            rw [e]; simp only [hx, ↓reduceIte]
            exact canon_inst s.overload o52 [] h52
          · have hx : ofW x ≠ 52 := fun h => hc ((ofW_eq x 52).mp h)
            have e : s2.overload = s.overload := by
              simp [s2, lengthM, s1, codeM_marks s x h0 h255, hc]
            rw [e]; simp only [hx, ↓reduceIte]
            exact h52
        have c53 : Canon s2.kind (if ofW x = 53 then joinO o53 (some []) else o53) := by
          by_cases hc : x = 53#u8
          · have hx : ofW x = 53 := (ofW_eq x 53).mpr hc
            have e : s2.kind = instM s.kind [] := by
              simp [s2, lengthM, s1, codeM_marks s x h0 h255, hc]
            rw [e]; simp only [hx, ↓reduceIte]
            exact canon_inst s.kind o53 [] h53
          · have hx : ofW x ≠ 53 := fun h => hc ((ofW_eq x 53).mp h)
            have e : s2.kind = s.kind := by
              simp [s2, lengthM, s1, codeM_marks s x h0 h255, hc]
            rw [e]; simp only [hx, ↓reduceIte]
            exact h53
        have hcode : s2.code = x := by simp [s2, lengthM, s1, codeM, h0, h255]
        by_cases hfit : y.val ≤ data.length
        · simp only [hfit, ↓reduceIte]
          by_cases hy0 : y = 0#u8
          · -- An empty value: straight back to a code.
            have hyv : y.val = 0 := by rw [hy0]; rfl
            have hp2 : s2.phase = .Code := by simp [s2, lengthM, hy0]
            have hs2 : Inv s2 := ⟨by rw [hleft]; have := u8_lt y; omega, fun h => by simp_all⟩
            obtain ⟨hstop, hcanon⟩ := ih data (by simp at hl; omega) s2 _ _ hp2 hs2 c52 c53
            simp only [hyv, List.drop_zero, List.take_zero] at hstop hcanon ⊢
            have hd : (data.map ofW) = (data.map ofW) := rfl
            refine ⟨hstop, fun hne => ?_⟩
            obtain ⟨k52, k53⟩ := hcanon hne
            refine ⟨?_, ?_⟩
            · rw [collect_inst]
              by_cases h52' : ofW x = 52 <;> simp_all
            · rw [collect_inst]
              by_cases h53' : ofW x = 53 <;> simp_all
          · -- A value of `y` octets, taken in one step.
            have hyp : 1 ≤ y.val := by
              have : y.val ≠ 0 := fun h => hy0 (UScalar.eq_of_val_eq (by simpa using h))
              omega
            have hp2 : s2.phase = .Value := by simp [s2, lengthM, hy0]
            obtain ⟨h, t, hht⟩ : ∃ h t, data.take y.val = h :: t := by
              cases hd : data.take y.val with
              | nil => have := congrArg List.length hd; rw [List.length_take, List.length_nil] at this; omega
              | cons h t => exact ⟨h, t, rfl⟩
            have htl : t.length + 1 = y.val := by
              have := congrArg List.length hht; simp at this; omega
            have hsplit : data = data.take y.val ++ data.drop y.val := (List.take_append_drop _ _).symm
            have hv : feed fullM byteM s2 (data.take y.val) = (valueM s2 h y.val, []) := by
              rw [hht, feed_value t s2 h hp2 (by rw [hleft]; omega), htl]
            have hfeed : feed fullM byteM s2 data =
                feed fullM byteM (valueM s2 h y.val) (data.drop y.val) := by
              conv_lhs => rw [hsplit]
              exact feed_append _ _ _ _ _ _ hv
            let s3 := valueM s2 h y.val
            have hp3 : s3.phase = .Code := by simp [s3, valueM, hleft]
            have hs3 : Inv s3 := valueM_inv s2 ⟨by rw [hleft]; have := u8_lt y; omega,
              fun _ => by rw [hleft]; exact hyp⟩ h y.val
            have k52 : Canon s3.overload
                (if ofW x = 52 then joinO o52 (some ((data.take y.val).map ofW)) else o52) := by
              have := canon_inst s.overload o52 (data.take y.val) h52
              by_cases hc : x = 52#u8
              · have hx52 : ofW x = 52 := (ofW_eq x 52).mpr hc
                rw [hht] at this ⊢
                simp only [hx52, ↓reduceIte]
                have e : s3.overload = instM s.overload (h :: t) := by
                  simp [s3, valueM, hc, s2, lengthM, s1, codeM_marks s x h0 h255, instM,
                    htl]
                rw [e]
                exact this
              · have hx52 : ofW x ≠ 52 := fun h => hc ((ofW_eq x 52).mp h)
                simp only [hx52, ↓reduceIte]
                have e : s3.overload = s.overload := by
                  simp [s3, valueM, hc, s2, lengthM, s1, codeM_marks s x h0 h255]
                rw [e]
                exact h52
            have k53 : Canon s3.kind
                (if ofW x = 53 then joinO o53 (some ((data.take y.val).map ofW)) else o53) := by
              have := canon_inst s.kind o53 (data.take y.val) h53
              by_cases hc : x = 53#u8
              · have hx53 : ofW x = 53 := (ofW_eq x 53).mpr hc
                rw [hht] at this ⊢
                simp only [hx53, ↓reduceIte]
                have e : s3.kind = instM s.kind (h :: t) := by
                  simp [s3, valueM, hc, s2, lengthM, s1, codeM_marks s x h0 h255,
                    instM, htl]
                rw [e]
                exact this
              · have hx53 : ofW x ≠ 53 := fun h => hc ((ofW_eq x 53).mp h)
                simp only [hx53, ↓reduceIte]
                have e : s3.kind = s.kind := by
                  simp [s3, valueM, hc, s2, lengthM, s1, codeM_marks s x h0 h255]
                rw [e]
                exact h53
            obtain ⟨hstop, hcanon⟩ := ih (data.drop y.val) (by simp at hl ⊢; omega) s3 _ _ hp3 hs3
              k52 k53
            rw [show s2 = lengthM (codeM s x) y from rfl] at hfeed
            rw [hfeed, ← List.map_drop, ← List.map_take]
            refine ⟨hstop, fun hne => ?_⟩
            obtain ⟨c1, c2⟩ := hcanon hne
            refine ⟨?_, ?_⟩
            · rw [collect_inst]; exact c1
            · rw [collect_inst]; exact c2
        · -- The value runs past the area.
          simp only [hfit, ↓reduceIte]
          have hyp : 1 ≤ y.val := by omega
          have hy0 : y ≠ 0#u8 := fun h => by rw [h] at hyp; simp at hyp
          have hp2 : s2.phase = .Value := by simp [s2, lengthM, hy0]
          refine ⟨?_, fun h => absurd rfl h⟩
          cases data with
          | nil => simp [feed, StopIs, hp2, s2]
          | cons h t =>
            rw [feed_value t s2 h hp2 (by rw [hleft]; simp at hfit; omega)]
            right
            rw [valueM_phase_mid _ _ _ (by rw [hleft]; simp at hfit; omega), hp2]

#print axioms feed_scan

theorem chaddr_val : dhcp.CHADDR_AT.val = 28 := by simp [dhcp.CHADDR_AT]
theorem sname_val : dhcp.SNAME_AT.val = 44 := by simp [dhcp.SNAME_AT]
theorem file_val : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
theorem options_val : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
theorem min_val : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
theorem max_val : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]

theorem overload_file_eq (o : dhcp.Overload) :
    dhcp.Overload.file o = ok (match o with | .File | .Both => true | _ => false) := by
  cases o <;> rfl

theorem overload_sname_eq (o : dhcp.Overload) :
    dhcp.Overload.sname o = ok (match o with | .Sname | .Both => true | _ => false) := by
  cases o <;> rfl

theorem from_client_eq (k : dhcp.MessageType) :
    dhcp.MessageType.from_client k =
      ok (match k with | .Discover | .Request | .Decline | .Release | .Inform => true | _ => false) := by
  cases k <;> rfl

end DhcpRead
