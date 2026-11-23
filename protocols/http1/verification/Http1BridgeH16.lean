import Http1BridgeIpLiteral

/-! # `uri::piece` from no octets read, against one `h16 ":"`

`pieceM` (`Http1BridgeUriMirror`) is `uri::piece` on octets. Read from the
front of the octets `s`, with nothing read yet, it reads one `h16` and its
":" cleanly (`PcClean`: no end, no refusal, no "::", one group) exactly when
the octets it read are an `h16c` (RFC 3986 3.2.2, `h16 ":"`). `pcClean_iff`
says this for every `s`. -/

open Http1Spec Http1Spec.Ref

namespace Http1Bridge

set_option autoImplicit false

/-- The state `uri::ipv6_address` starts from: no octets read. -/
abbrev pcInit : PSt := ⟨0, 0, false, false, false, false⟩

/-- The piece read one group and its ":" and goes on: not done, not refused,
no "::", not open, one group. -/
def PcClean (st : PSt) : Prop :=
  st.refused = false ∧ st.done = false ∧ st.compressed = false ∧ st.opn = false ∧ st.count = 1

theorem pcLtOfSome {α : Type} {l : List α} {n : Nat} {a : α}
    (h : l[n]? = some a) : n < l.length := by
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem pcInv {w : Bytes} (h : h16c w) :
    ∃ a, w = a ++ [bColon] ∧ a.all isHexdig = true ∧ 1 ≤ a.length ∧ a.length ≤ 4 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  have hb' : b = [bColon] := hb
  subst hb'
  obtain ⟨h1, h4, hx⟩ := (h16_iff a).mp ha
  exact ⟨a, rfl, hx, h1, h4⟩

theorem pcNil : ¬ h16c [] := by
  intro h
  obtain ⟨a, ha, -⟩ := pcInv h
  exact absurd ha.symm (by simp)

theorem pcCountHex : ∀ a : Bytes, a.all isHexdig = true → a.count bColon = 0
  | [], _ => rfl
  | x :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hx : x ≠ bColon := by
      rintro rfl
      exact absurd h.1 (by decide)
    rw [List.count_cons, pcCountHex r h.2]
    simp [hx]

theorem pcCount {w : Bytes} (h : h16c w) : w.count bColon = 1 := by
  obtain ⟨a, rfl, ha, -, -⟩ := pcInv h
  rw [List.count_append, pcCountHex a ha]
  simp

theorem pcTakeSelf (p : Http1Spec.Byte → Bool) : ∀ s : Bytes,
    s.take (s.takeWhile p).length = s.takeWhile p
  | [] => rfl
  | x :: xs => by
    by_cases hx : p x = true
    · simp [hx, pcTakeSelf p xs]
    · simp [hx]

theorem pcTakeAll (p : Http1Spec.Byte → Bool) : ∀ s : Bytes, (s.takeWhile p).all p = true
  | [] => rfl
  | x :: xs => by
    by_cases hx : p x = true
    · simp [hx, pcTakeAll p xs]
    · simp [hx]

theorem pcIpv4NoColon {ip : Bytes} (h : ipv4address ip) : bColon ∉ ip := by
  intro hc
  obtain ⟨o, tail, rfl, ho, ht⟩ := (ipv4address_iff ip).mp h
  rcases List.mem_append.mp hc with h1 | h2
  · exact absurd (decOctet_digits ho bColon h1) (by decide)
  · exact absurd (List.all_eq_true.mp (dotOctets_chars 3 tail ht) bColon h2) (by decide)

theorem pcClean_iff (s : Bytes) :
    PcClean (pieceM s pcInit) ↔ h16c (s.take (pieceM s pcInit).pos) := by
  obtain ⟨L, hLd⟩ : ∃ L, (s.takeWhile isHexdig).length = L := ⟨_, rfl⟩
  have hL : ((s.drop pcInit.pos).takeWhile isHexdig).length = L := by
    show ((s.drop 0).takeWhile isHexdig).length = L
    rw [List.drop_zero]
    exact hLd
  have hall : (s.take L).all isHexdig = true := by
    rw [← hLd, pcTakeSelf isHexdig s]
    exact pcTakeAll isHexdig s
  have hd0 : s.drop pcInit.pos = s := by
    show s.drop 0 = s
    exact List.drop_zero
  by_cases h0 : L = 0
  · rw [piece_none hL h0]
    constructor
    · intro h
      simp [PcClean] at h
    · intro h
      exact (pcNil (by simpa [pcInit] using h)).elim
  by_cases hd : s[L]? = some bDot
  · rw [piece_dot hL h0 (by simpa [pcInit] using hd)]
    cases hR : ipv4RunLen (s.drop pcInit.pos) with
    | none =>
      constructor
      · intro h
        simp [PcClean] at h
      · intro h
        exact (pcNil (by simpa [pcInit] using h)).elim
    | some n =>
      obtain ⟨ip, rest, hs, hip, hn, -⟩ := ipv4RunLen_split hR
      rw [hd0] at hs
      have htake : s.take n = ip := by
        rw [hn, hs, List.take_left]
      constructor
      · intro h
        simp [PcClean] at h
      · intro h
        have h' : h16c (s.take n) := by simpa [pcInit] using h
        have hc : bColon ∈ s.take n := by
          obtain ⟨a, ha, -⟩ := pcInv h'
          rw [ha]
          simp
        rw [htake] at hc
        exact (pcIpv4NoColon hip hc).elim
  by_cases hlong : L > 4
  · rw [piece_long hL h0 (by simpa [pcInit] using hd) hlong]
    constructor
    · intro h
      simp [PcClean] at h
    · intro h
      exact (pcNil (by simpa [pcInit] using h)).elim
  by_cases hc : s[L]? = some bColon
  · by_cases hc2 : s[L + 1]? = some bColon
    · rw [piece_dcolon hL h0 (by simpa [pcInit] using hd) hlong
        (by simpa [pcInit] using hc) (by simpa [pcInit] using hc2)]
      constructor
      · intro h
        simp [PcClean] at h
      · intro h
        have h2 : h16c (s.take (L + 2)) := by simpa [pcInit] using h
        have hE : s.take (L + 2) = s.take L ++ [bColon, bColon] := by
          rw [show L + 2 = L + 1 + 1 from rfl, List.take_add_one, List.take_add_one]
          simp [hc, hc2]
        have hcount := pcCount h2
        rw [hE] at hcount
        simp [List.count_append, pcCountHex _ hall] at hcount
    · rw [piece_colon hL h0 (by simpa [pcInit] using hd) hlong
        (by simpa [pcInit] using hc) (by simpa [pcInit] using hc2)]
      have hLs : L < s.length := pcLtOfSome hc
      have hT : s.take (L + 1) = s.take L ++ [bColon] := by
        rw [List.take_add_one]
        simp [hc]
      have hlen : (s.take L).length = L := by
        rw [List.length_take]
        omega
      have hkey : h16c (s.take (L + 1)) := by
        rw [hT]
        exact h16c_of ((h16_iff (s.take L)).mpr ⟨by rw [hlen]; omega, by rw [hlen]; omega, hall⟩)
      constructor
      · intro _
        simpa [pcInit] using hkey
      · intro _
        simp [PcClean]
  · rw [piece_last hL h0 (by simpa [pcInit] using hd) hlong (by simpa [pcInit] using hc)]
    constructor
    · intro h
      simp [PcClean] at h
    · intro h
      have h' : h16c (s.take L) := by simpa [pcInit] using h
      obtain ⟨a, ha, -⟩ := pcInv h'
      have hmem : bColon ∈ s.take L := by
        rw [ha]
        simp
      exact absurd ((List.all_eq_true.mp hall) bColon hmem) (by decide)

end Http1Bridge
