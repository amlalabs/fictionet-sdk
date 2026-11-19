import IpEchoSenderOptions

/-! # The options of a send, as asked and as stamped

`SendOptions4` checks the option area on the wire (`wireOptions4`): the
requested options padded to IHL (`paddedOptions4`), with every Timestamp in
which nothing is recorded stamped by this host (`stampArea` with `fresh`).
Stamping such a Timestamp writes only its pointer, its overflow count and its
slots. So when stamping keeps the area's length, the area as asked frames as
the stamped one does, option for option (`stamp_back`), and a sender rule
broken on the wire is broken as asked. With the accept direction already
proved (`stampArea_sender_policy`), the sender rules hold on the wire exactly
when they hold on the padded area as asked (`sendOptions4_iff`), which is what
the engine checks before it stamps. -/

namespace IpSpec

open FictionetSpec.Ip (byteAt overwrite frameIpv4Options ipv4OptionErrors Ipv4OptionsError
  decodeIpv4Option RawOption Ipv4SecurityLevel Ipv4Option)
open IpSpec.Interface (sender_options_facts sender_options_no_errors stampArea_sender_policy
  overwrite_take_before overwrite_before_byte timestamp_sender_iff raw_tlv_metadata
  option_two_octets SenderApart)

section Lengths

theorem overwrite_length_ge (l v : List UInt8) (off : Nat) :
    l.length ≤ (overwrite l off v).length := by
  simp only [overwrite, List.length_append, List.length_take, List.length_drop]
  omega

theorem reflect_length_ge (now : Nat) (src o : List UInt8) :
    o.length ≤ (reflectOption4 now src o).length := by
  unfold reflectOption4
  dsimp only
  split_ifs <;> first
    | exact le_rfl
    | exact le_trans (overwrite_length_ge _ _ _) (overwrite_length_ge _ _ _)
    | exact overwrite_length_ge _ _ _

theorem stampArea_length_ge (now : Nat) (me : Option (List UInt8)) (fresh : Bool) :
    ∀ fuel (l : List UInt8), l.length ≤ (stampArea now me fresh fuel l).length := by
  intro fuel
  induction fuel with
  | zero => intro l; cases l <;> simp [stampArea]
  | succ f ih =>
    intro l
    cases l with
    | nil => simp [stampArea]
    | cons kind rest =>
      simp only [stampArea]
      split_ifs
      · exact le_rfl
      · simpa using ih rest
      · cases rest with
        | nil => simp
        | cons len data =>
          simp only
          have h1 := ih (data.drop (len.toNat - 2))
          split_ifs
          · have h2 := reflect_length_ge now (me.getD [])
              (kind :: len :: data.take (len.toNat - 2))
            simp only [List.length_append, List.length_cons, List.length_take,
              List.length_drop] at h1 h2 ⊢
            omega
          · simp only [List.length_append, List.length_cons, List.length_take,
              List.length_drop] at h1 ⊢
            omega

end Lengths

/-! ## One Timestamp in which nothing is recorded -/

section Fresh

theorem stamp_set_three (o : List UInt8) (off : Nat) (v : List UInt8) (x : UInt8)
    (start : 4 ≤ off) (long : 4 ≤ o.length) :
    byteAt (overwrite (overwrite o off v) 2 [x]) 3 = byteAt o 3 := by
  have inner : 3 < (overwrite o off v).length := lt_of_lt_of_le (by omega) (overwrite_length_ge o v off)
  rw [Reassembly6.overwrite_one _ 2 _ (by omega), Reassembly6.byteAt_set_ne _ 2 3 _ (by omega),
    overwrite_before_byte o v off 3 (by omega) (by omega)]

/-- Stamping a Timestamp whose pointer is 5 keeps its type and length octets. -/
theorem reflect_fresh_prefix (now : Nat) (src o : List UInt8) (kind : byteAt o 0 = 68)
    (pointer : byteAt o 2 = 5) (two : 2 ≤ o.length) :
    (reflectOption4 now src o).take 2 = o.take 2 := by
  unfold reflectOption4
  simp only [kind, pointer, Nat.reduceEqDiff, ite_false, ite_true]
  split_ifs <;> first
    | rfl
    | exact overwrite_take_before _ _ _ _ (by omega) two
    | (rw [overwrite_take_before _ _ _ 2 (by omega) (le_trans two (overwrite_length_ge _ _ _))]
       exact overwrite_take_before _ _ _ _ (by omega) two)

/-- Stamping a Timestamp whose pointer is 5 keeps its flag. -/
theorem reflect_fresh_flag (now : Nat) (src o : List UInt8) (kind : byteAt o 0 = 68)
    (pointer : byteAt o 2 = 5) (long : 4 ≤ o.length) :
    byteAt (reflectOption4 now src o) 3 % 16 = byteAt o 3 % 16 := by
  unfold reflectOption4
  simp only [kind, pointer, Nat.reduceEqDiff, ite_false, ite_true]
  split_ifs
  · rw [Reassembly6.overwrite_one _ 3 _ (by omega), Reassembly6.byteAt_set_self _ 3 _ (by omega)]
    simp only [UInt8.toNat_ofNat']
    omega
  · rfl
  all_goals first
    | rfl
    | rw [stamp_set_three _ _ _ _ (by omega) long]

/-- A stamped fresh Timestamp that breaks no sender rule broke none before. -/
theorem fresh_clear_back (now : Nat) (src : List UInt8) (q : Nat) (kind len : UInt8)
    (data : List UInt8) (k68 : kind.toNat = 68) (size : data.length = len.toNat - 2)
    (pointer : byteAt (kind :: len :: data) 2 = 5)
    (clear : ipv4OptionErrors q
      (.tlv 68 len.toNat ((reflectOption4 now src (kind :: len :: data)).drop 2)) true = []) :
    ipv4OptionErrors q (.tlv 68 len.toNat data) true = [] := by
  rw [timestamp_sender_iff] at clear ⊢
  obtain ⟨long, -, flag, -⟩ := clear
  have k : byteAt (kind :: len :: data) 0 = 68 := by simpa [byteAt] using k68
  have l4 : 4 ≤ (kind :: len :: data).length := by simp; omega
  have same := reflect_fresh_flag now src _ k pointer l4
  have d0 : byteAt data 0 = 5 := by simpa [byteAt] using pointer
  have d1 : byteAt ((reflectOption4 now src (kind :: len :: data)).drop 2) 1 =
      byteAt (reflectOption4 now src (kind :: len :: data)) 3 := by
    simp [byteAt, List.getElem?_drop]
  have d1' : byteAt data 1 = byteAt (kind :: len :: data) 3 := by simp [byteAt]
  rw [d1] at flag
  refine ⟨long, by omega, ?_, fun _ => by rw [d0]; simp⟩
  rw [d1', ← same]
  exact flag

end Fresh

/-! ## The area as asked frames as the stamped one -/

section Back

/-- An item of an area and the item of its stamping at the same place: the
same option, or two Timestamps of one length. -/
def SameSlot (before after : Nat × RawOption) : Prop :=
  before.1 = after.1 ∧
    (after.2 = before.2 ∨ ∃ len d d', before.2 = .tlv 68 len d ∧ after.2 = .tlv 68 len d')

theorem frame_tlv (pos : Nat) (kind len : UInt8) (data : List UInt8)
    (k0 : kind.toNat ≠ 0) (k1 : kind.toNat ≠ 1) :
    frameIpv4Options pos (kind :: len :: data) =
      if len.toNat < 2 ∨ len.toNat - 2 > data.length then
        { items := [], padStart := pos, padding := [], error := some (.optionBadLength (pos + 1)) }
      else
        { frameIpv4Options (pos + len.toNat) (data.drop (len.toNat - 2)) with
          items := (pos, .tlv kind.toNat len.toNat (data.take (len.toNat - 2))) ::
            (frameIpv4Options (pos + len.toNat) (data.drop (len.toNat - 2))).items } := by
  rw [frameIpv4Options.eq_def]
  simp only [k0, k1, ite_false]

theorem frame_nop' (pos : Nat) (kind : UInt8) (rest : List UInt8) (k1 : kind.toNat = 1) :
    frameIpv4Options pos (kind :: rest) =
      { frameIpv4Options (pos + 1) rest with
        items := (pos, .single 1) :: (frameIpv4Options (pos + 1) rest).items } := by
  rw [frameIpv4Options.eq_def]
  simp only [k1, Nat.reduceEqDiff, ite_false, ite_true]

/-- The conclusion of `stamp_back` for an area and its stamping. -/
def Back (position : Nat) (area out : List UInt8) : Prop :=
  (frameIpv4Options position area).error = (frameIpv4Options position out).error ∧
  (frameIpv4Options position area).padding = (frameIpv4Options position out).padding ∧
  List.Forall₂ SameSlot (frameIpv4Options position area).items (frameIpv4Options position out).items ∧
  ((∀ item ∈ (frameIpv4Options position out).items, ipv4OptionErrors item.1 item.2 true = []) →
    ∀ item ∈ (frameIpv4Options position area).items, ipv4OptionErrors item.1 item.2 true = [])

theorem back_refl (position : Nat) (area : List UInt8) : Back position area area :=
  ⟨rfl, rfl, List.forall₂_same.mpr (fun _ _ => ⟨rfl, Or.inl rfl⟩), fun h => h⟩

/-- Stamping fresh Timestamps keeps the framing of the area when it keeps its
length: the same framing error, the same padding, items at the same places
that are equal or both Timestamps, and an item of the area breaks a sender
rule only when its stamped item does. -/
theorem stamp_back (now : Nat) (me : Option (List UInt8)) :
    ∀ fuel (area : List UInt8) (position : Nat), area.length ≤ fuel →
      (stampArea now me true fuel area).length = area.length →
      Back position area (stampArea now me true fuel area) := by
  intro fuel
  induction fuel with
  | zero =>
    intro area position enough _
    have : area = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simpa [stampArea] using back_refl position []
  | succ f ih =>
    intro area position enough same
    cases area with
    | nil => simpa [stampArea] using back_refl position []
    | cons kind rest =>
      by_cases k0 : kind.toNat = 0
      · have h : stampArea now me true (f + 1) (kind :: rest) = kind :: rest := by
          simp [stampArea, k0]
        rw [h]; exact back_refl _ _
      by_cases k1 : kind.toNat = 1
      · have h : stampArea now me true (f + 1) (kind :: rest) =
            kind :: stampArea now me true f rest := by simp [stampArea, k1]
        rw [h] at same ⊢
        obtain ⟨e, p, fa, cl⟩ := ih rest (position + 1) (by simp at enough; omega)
          (by simpa using same)
        unfold Back
        rw [frame_nop' _ _ _ k1, frame_nop' _ _ _ k1]
        refine ⟨e, p, List.Forall₂.cons ⟨rfl, Or.inl rfl⟩ fa, ?_⟩
        intro clear item mem
        rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · exact cl (fun i m => clear i (List.mem_cons_of_mem _ m)) item mem
      cases rest with
      | nil =>
        have h : stampArea now me true (f + 1) [kind] = [kind] := by simp [stampArea, k0, k1]
        rw [h]; exact back_refl _ _
      | cons len data =>
        -- The option the stamping reads, the piece it writes, and the rest.
        let o := kind :: len :: data.take (len.toNat - 2)
        let c := kind.toNat = 68 ∧ (me.isSome ∨ byteAt o 3 % 16 = 0) ∧ (true = false ∨ byteAt o 2 = 5)
        obtain ⟨piece, hpiece⟩ : ∃ p, p = if c then reflectOption4 now (me.getD []) o else o := ⟨_, rfl⟩
        obtain ⟨S, hS⟩ : ∃ S, S = stampArea now me true f (data.drop (len.toNat - 2)) := ⟨_, rfl⟩
        have h : stampArea now me true (f + 1) (kind :: len :: data) = piece ++ S := by
          rw [hpiece, hS]; simp only [stampArea, k0, k1, ite_false]; rfl
        rw [h] at same ⊢
        have lo : o.length = 2 + (data.take (len.toNat - 2)).length := by simp [o]; omega
        have g1 : o.length ≤ piece.length := by
          rw [hpiece]; split
          · exact reflect_length_ge _ _ _
          · exact le_rfl
        have g2 := stampArea_length_ge now me true f (data.drop (len.toNat - 2))
        have total : (data.take (len.toNat - 2)).length + (data.drop (len.toNat - 2)).length =
            data.length := by simp; omega
        simp only [List.length_append, List.length_cons] at same
        have pl : piece.length = o.length := by
          rw [← hS] at g2; omega
        have sl : S.length = (data.drop (len.toNat - 2)).length := by
          rw [← hS] at g2; omega
        have pre : piece.take 2 = [kind, len] := by
          rw [hpiece]; split
          · rename_i hc
            rw [reflect_fresh_prefix _ _ _ (by simpa [o, byteAt] using hc.1)
              (by rcases hc.2.2 with h | h; · cases h
                  · exact h) (by simp [o])]
            simp [o]
          · simp [o]
        have hp : piece = kind :: len :: piece.drop 2 := option_two_octets piece kind len pre
        have dl : (piece.drop 2).length = (data.take (len.toNat - 2)).length := by
          rw [List.length_drop, pl, lo]; omega
        unfold Back
        rw [hp, List.cons_append, List.cons_append, frame_tlv _ _ _ _ k0 k1,
          frame_tlv _ _ _ _ k0 k1]
        by_cases bad : len.toNat < 2 ∨ len.toNat - 2 > data.length
        · have bad' : len.toNat < 2 ∨ len.toNat - 2 > (piece.drop 2 ++ S).length := by
            simp only [List.length_append, dl, sl]; omega
          simp only [bad, bad', ite_true]
          exact ⟨trivial, trivial, List.Forall₂.nil, fun _ _ h => by simp at h⟩
        · have bad' : ¬ (len.toNat < 2 ∨ len.toNat - 2 > (piece.drop 2 ++ S).length) := by
            simp only [List.length_append, dl, sl]; omega
          simp only [bad, bad', ite_false]
          have tl : (data.take (len.toNat - 2)).length = len.toNat - 2 := by simp; omega
          have t1 : (piece.drop 2 ++ S).take (len.toNat - 2) = piece.drop 2 := by
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have t2 : (piece.drop 2 ++ S).drop (len.toNat - 2) = S := by
            rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
              List.nil_append]
          rw [t1, t2]
          obtain ⟨e, p, fa, cl⟩ := ih (data.drop (len.toNat - 2)) (position + len.toNat)
            (by simp at enough ⊢; omega) (by rw [← hS]; exact sl)
          rw [← hS] at e p fa cl
          -- The head items, and whether the piece is the option as asked.
          have head : SameSlot (position, .tlv kind.toNat len.toNat (data.take (len.toNat - 2)))
              (position, .tlv kind.toNat len.toNat (piece.drop 2)) ∧
              (ipv4OptionErrors position (.tlv kind.toNat len.toNat (piece.drop 2)) true = [] →
                ipv4OptionErrors position
                  (.tlv kind.toNat len.toNat (data.take (len.toNat - 2))) true = []) := by
            by_cases hc : c
            · have k68 : kind.toNat = 68 := hc.1
              have p5 : byteAt o 2 = 5 := by rcases hc.2.2 with h | h; · cases h
                                             · exact h
              have pe : piece = reflectOption4 now (me.getD []) o := by rw [hpiece]; simp only [hc, ite_true]
              refine ⟨⟨rfl, Or.inr ⟨len.toNat, _, _, by rw [k68], by rw [k68]⟩⟩, ?_⟩
              intro clear
              rw [k68] at clear ⊢
              rw [pe] at clear
              exact fresh_clear_back now (me.getD []) position kind len _ k68 tl p5 clear
            · have pe : piece = o := by rw [hpiece]; simp only [hc, ite_false]
              have pd : piece.drop 2 = data.take (len.toNat - 2) := by rw [pe]; rfl
              rw [pd]
              exact ⟨⟨rfl, Or.inl rfl⟩, id⟩
          refine ⟨e, p, List.Forall₂.cons head.1 fa, ?_⟩
          intro clear item mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact head.2 (clear _ (List.mem_cons_self ..))
          · exact cl (fun i m => clear i (List.mem_cons_of_mem _ m)) item mem

end Back

/-! ## The sender rules, as asked -/

section Iff

/-- RFC 791 3.1: only assigned Security levels are sent, and no Security
option of another length (`SendOptions4`'s third clause). -/
def SecurityOk (area : List UInt8) : Prop :=
  ∀ o ∈ (frameIpv4Options 20 area).items.map (fun item => decodeIpv4Option item.2),
    match o with
    | .security level _ _ _ => Ipv4SecurityLevel level
    | .other 130 _ => False
    | _ => True

theorem decode_timestamp (len : Nat) (d : List UInt8) :
    ∃ p o f r, decodeIpv4Option (.tlv 68 len d) = .timestamp p o f r := by
  unfold decodeIpv4Option
  simp

theorem sameSlot_meta {a b : Nat × RawOption} (h : SameSlot a b) :
    (decodeIpv4Option b.2).onceKind = (decodeIpv4Option a.2).onceKind ∧
    (decodeIpv4Option b.2).isSourceRoute = (decodeIpv4Option a.2).isSourceRoute := by
  rcases h.2 with e | ⟨len, d, d', ea, eb⟩
  · rw [e]; exact ⟨rfl, rfl⟩
  · rw [ea, eb]; exact raw_tlv_metadata 68 len d' d

/-- The security clause holds for an item exactly when it holds for the item
in the same slot. -/
theorem sameSlot_security {a b : Nat × RawOption} (h : SameSlot a b) :
    (match decodeIpv4Option a.2 with
      | .security level _ _ _ => Ipv4SecurityLevel level
      | .other 130 _ => False
      | _ => True) ↔
    (match decodeIpv4Option b.2 with
      | .security level _ _ _ => Ipv4SecurityLevel level
      | .other 130 _ => False
      | _ => True) := by
  rcases h.2 with e | ⟨len, d, d', ea, eb⟩
  · rw [e]
  · rw [ea, eb]
    obtain ⟨p, o, f, r, hd⟩ := decode_timestamp len d
    obtain ⟨p', o', f', r', hd'⟩ := decode_timestamp len d'
    rw [hd, hd']

theorem security_transfer {l l' : List (Nat × RawOption)} (h : List.Forall₂ SameSlot l l')
    (ok : ∀ o ∈ l'.map (fun item => decodeIpv4Option item.2),
      match o with
      | .security level _ _ _ => Ipv4SecurityLevel level
      | .other 130 _ => False
      | _ => True) :
    ∀ o ∈ l.map (fun item => decodeIpv4Option item.2),
      match o with
      | .security level _ _ _ => Ipv4SecurityLevel level
      | .other 130 _ => False
      | _ => True := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro o mem
    simp only [List.map_cons, List.mem_cons] at mem ok
    rcases mem with rfl | mem
    · exact (sameSlot_security hab).mpr (ok _ (Or.inl rfl))
    · exact ih (fun o m => ok o (Or.inr m)) o mem

theorem security_transfer' {l l' : List (Nat × RawOption)} (h : List.Forall₂ SameSlot l l')
    (ok : ∀ o ∈ l.map (fun item => decodeIpv4Option item.2),
      match o with
      | .security level _ _ _ => Ipv4SecurityLevel level
      | .other 130 _ => False
      | _ => True) :
    ∀ o ∈ l'.map (fun item => decodeIpv4Option item.2),
      match o with
      | .security level _ _ _ => Ipv4SecurityLevel level
      | .other 130 _ => False
      | _ => True := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro o mem
    simp only [List.map_cons, List.mem_cons] at mem ok
    rcases mem with rfl | mem
    · exact (sameSlot_security hab).mp (ok _ (Or.inl rfl))
    · exact ih (fun o m => ok o (Or.inr m)) o mem

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} (mem : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at mem
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y, List.mem_cons_self .., hxy⟩
    · obtain ⟨b, mb, hb⟩ := ih mem
      exact ⟨b, List.mem_cons_of_mem _ mb, hb⟩

theorem apart_transfer {l l' : List (Nat × RawOption)} (h : List.Forall₂ SameSlot l l')
    (apart : l'.Pairwise (fun a b => SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2))) :
    l.Pairwise (fun a b => SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2)) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a b l1 l2 hab hrest ih =>
    rw [List.pairwise_cons] at apart ⊢
    refine ⟨?_, ih apart.2⟩
    intro a' mem
    obtain ⟨b', mem', hab'⟩ := forall₂_mem_left hrest mem
    have hx := apart.1 b' mem'
    obtain ⟨k1, s1⟩ := sameSlot_meta hab
    obtain ⟨k2, s2⟩ := sameSlot_meta hab'
    simpa only [SenderApart, k1, k2, s1, s2] using hx

/-- RFC 791 3.1, RFC 1122 3.2.1.8(e): with an IPv4 source, the options of a
send meet `SendOptions4` on the wire exactly when the padded area as asked
breaks no sender rule and carries only assigned Security levels. -/
theorem sendOptions4_iff (s : Machine) (req : Send) (src4 : req.source.length = 4)
    (h40 : req.options.length ≤ 40) :
    SendOptions4 s req ↔
      (∀ e, ¬ Ipv4OptionsError (paddedOptions4 req) e true) ∧ SecurityOk (paddedOptions4 req) := by
  have pl : (paddedOptions4 req).length = 4 * ((req.options.length + 3) / 4) := by
    simp [paddedOptions4]; omega
  have wire : wireOptions4 s req =
      stampArea s.now (some req.source) true (paddedOptions4 req).length (paddedOptions4 req) := rfl
  constructor
  · rintro ⟨len, valid, security⟩
    rw [wire] at len valid security
    obtain ⟨e, p, fa, cl⟩ := stamp_back s.now (some req.source) _ (paddedOptions4 req) 20 le_rfl
      (by rw [len, pl])
    obtain ⟨framed, clear, apart, padding⟩ := sender_options_facts _ valid
    refine ⟨sender_options_no_errors _ (by rw [e]; exact framed) (cl clear) (apart_transfer fa apart)
      (by rw [p]; exact padding), security_transfer fa security⟩
  · rintro ⟨valid, security⟩
    obtain ⟨framed, clear, apart, padding⟩ := sender_options_facts _ valid
    obtain ⟨len, valid'⟩ := stampArea_sender_policy s.now req.source (paddedOptions4 req) src4
      (paddedOptions4 req).length true le_rfl (by rw [pl]; omega) framed clear apart padding
    obtain ⟨-, -, fa, -⟩ := stamp_back s.now (some req.source) _ (paddedOptions4 req) 20 le_rfl len
    unfold SendOptions4
    rw [wire]
    exact ⟨by rw [len, pl], valid', security_transfer' fa security⟩

end Iff

end IpSpec

#print axioms IpSpec.stamp_back
#print axioms IpSpec.sendOptions4_iff
