import IpRustSendHead
import IpEchoSenderOptions

namespace IpSpec
open FictionetSpec.Ip (byteAt frameIpv4Options ipv4OptionErrors Ipv4OptionsError)
open FictionetSpec.Ip (RawOption decodeIpv4Option)
open Interface

/-- The options a noninitial fragment carries, from an option area `A`. -/
def copiedArea (A : List UInt8) : List UInt8 :=
  ((optionList 40 A).filter (fun o => byteAt o 0 / 128 == 1)).flatten

theorem copiedOptions4_eq (s : Machine) (req : Send) :
    copiedOptions4 s req = copiedArea (originOptions4 s req) := rfl

private def CopiedBytes (o : List UInt8) : Prop :=
  ∃ kind length data, o = kind :: length :: data ∧
    kind.toNat / 128 = 1 ∧ length.toNat = data.length + 2

private theorem copied_bytes (A : List UInt8) (hA : A.length ≤ 40)
    (framed : (frameIpv4Options 20 A).error = none) :
    ∀ o ∈ (optionList 40 A).filter (fun o => byteAt o 0 / 128 == 1), CopiedBytes o := by
  intro o member
  obtain ⟨member, copied⟩ := List.mem_filter.mp member
  rw [optionList_frame A 20 40 hA framed] at member
  obtain ⟨item, member, kept⟩ := List.mem_filterMap.mp member
  have shape := frame_raw_shape 20 A item member
  obtain ⟨position, raw⟩ := item
  cases raw with
  | single kind => cases kept
  | tlv kind length data =>
    obtain ⟨kb, _, _, lb, size⟩ := shape
    simp only [substantiveOption, Option.some.injEq] at kept
    subst o
    refine ⟨UInt8.ofNat kind, UInt8.ofNat length, data, rfl, ?_, ?_⟩
    · simpa [byteAt, Nat.mod_eq_of_lt kb] using copied
    · simpa [Nat.mod_eq_of_lt lb] using size

private theorem copied_list_readback (options : List (List UInt8))
    (shape : ∀ o ∈ options, CopiedBytes o) (n fuel : Nat)
    (enough : options.flatten.length ≤ fuel) :
    optionList fuel (options.flatten ++ List.replicate n 0) = options := by
  induction options generalizing fuel with
  | nil => cases fuel <;> cases n <;> rfl
  | cons o rest ih =>
    obtain ⟨kind, length, data, rfl, copied, size⟩ := shape o (by simp)
    have k0 : kind.toNat ≠ 0 := by omega
    have k1 : kind.toNat ≠ 1 := by omega
    have amount : length.toNat - 2 = data.length := by omega
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have tail := ih (fun o member => shape o (by simp [member])) fuel (by
        simp only [List.flatten_cons, List.length_append, List.length_cons] at enough
        omega)
      simpa only [List.flatten_cons, List.cons_append, List.append_assoc, optionList,
        k0, k1, ite_false, amount, List.take_left, List.drop_left] using
          congrArg (fun os => (kind :: length :: data) :: os) tail

/-- The copied options, padded with zeros, read back as the copied options
of `A`, with any fuel at least their length. -/
theorem optionList_copied (A : List UInt8) (hA : A.length ≤ 40)
    (framed : (frameIpv4Options 20 A).error = none) (n fuel : Nat)
    (hf : (copiedArea A).length ≤ fuel) :
    optionList fuel (copiedArea A ++ List.replicate n 0) =
      (optionList 40 A).filter (fun o => byteAt o 0 / 128 == 1) :=
  copied_list_readback _ (copied_bytes A hA framed) n fuel hf

private theorem copied_list_stamp (options : List (List UInt8))
    (shape : ∀ o ∈ options, CopiedBytes o) (now : Nat)
    (me : Option (List UInt8)) (fresh : Bool) (n fuel : Nat) :
    stampArea now me fresh fuel (options.flatten ++ List.replicate n 0) =
      options.flatten ++ List.replicate n 0 := by
  induction options generalizing fuel with
  | nil => exact stampArea_zeros now me fresh fuel n
  | cons o rest ih =>
    obtain ⟨kind, length, data, rfl, copied, size⟩ := shape o (by simp)
    have k0 : kind.toNat ≠ 0 := by omega
    have k1 : kind.toNat ≠ 1 := by omega
    have k68 : kind.toNat ≠ 68 := by omega
    have amount : length.toNat - 2 = data.length := by omega
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have tail := ih (fun o member => shape o (by simp [member])) fuel
      simpa only [List.flatten_cons, List.cons_append, List.append_assoc, stampArea,
        k0, k1, k68, ite_false, false_and, amount, List.take_left, List.drop_left] using
          congrArg (fun bytes => kind :: length :: (data ++ bytes)) tail

/-- Stamping changes nothing in the copied options: Timestamp (68) is not
copied (RFC 791 3.1). -/
theorem stampArea_copied (now : Nat) (me : Option (List UInt8)) (fresh : Bool)
    (A : List UInt8) (hA : A.length ≤ 40) (framed : (frameIpv4Options 20 A).error = none)
    (n : Nat) :
    stampArea now me fresh (copiedArea A ++ List.replicate n 0).length
      (copiedArea A ++ List.replicate n 0) = copiedArea A ++ List.replicate n 0 :=
  copied_list_stamp _ (copied_bytes A hA framed) now me fresh n _

private def optionRaw (o : List UInt8) : RawOption :=
  .tlv (byteAt o 0) (byteAt o 1) (o.drop 2)

private theorem copied_list_frame (options : List (List UInt8))
    (shape : ∀ o ∈ options, CopiedBytes o) (n position : Nat) :
    let f := frameIpv4Options position (options.flatten ++ List.replicate n 0)
    f.error = none ∧
      f.items.map Prod.snd = options.map optionRaw ++
        (if n = 0 then [] else [.single 0]) ∧
      f.padding = List.replicate (n - 1) 0 := by
  induction options generalizing position with
  | nil =>
    cases n with
    | zero => simp [frameIpv4Options]
    | succ n =>
      simp only [List.flatten_nil, List.nil_append, List.replicate_succ]
      rw [frameIpv4Options.eq_def]
      exact ⟨rfl, rfl, by simp⟩
  | cons o rest ih =>
    obtain ⟨kind, length, data, rfl, copied, size⟩ := shape o (by simp)
    have k0 : kind.toNat ≠ 0 := by omega
    have k1 : kind.toNat ≠ 1 := by omega
    have frame := frame_tlv_append position kind length.toNat data
      (rest.flatten ++ List.replicate n 0) k0 k1 size (UInt8.toNat_lt_size length)
    simp only [UInt8.ofNat_toNat, List.cons_append, List.nil_append] at frame
    simp only [List.flatten_cons, List.cons_append, List.append_assoc]
    rw [frame]
    obtain ⟨error, items, padding⟩ := ih (fun o member => shape o (by simp [member]))
      (position + length.toNat)
    refine ⟨error, ?_, padding⟩
    simpa [optionRaw, byteAt] using congrArg
      (RawOption.tlv kind.toNat length.toNat data :: ·) items

private theorem copied_raw_sublist (A : List UInt8) (hA : A.length ≤ 40)
    (framed : (frameIpv4Options 20 A).error = none) :
    (((optionList 40 A).filter (fun o => byteAt o 0 / 128 == 1)).map optionRaw).Sublist
      ((frameIpv4Options 20 A).items.map Prod.snd) := by
  rw [optionList_frame A 20 40 hA framed]
  have aux (items : List (Nat × RawOption)) (shape : ∀ item ∈ items, FramedRaw item.2) :
      (((items.filterMap substantiveOption).filter
        (fun o => byteAt o 0 / 128 == 1)).map optionRaw).Sublist (items.map Prod.snd) := by
    induction items with
    | nil => simp
    | cons item rest ih =>
      have tail := ih (fun item member => shape item (by simp [member]))
      cases kept : substantiveOption item with
      | none => simpa [List.filterMap_cons, kept] using tail.cons item.2
      | some bytes =>
        have raw := (substantive_roundtrip item (shape item (by simp)) bytes kept).1
        by_cases copied : (byteAt bytes 0 / 128 == 1) = true
        · simpa [List.filterMap_cons, kept, copied, optionRaw, raw] using tail.cons_cons item.2
        · simpa [List.filterMap_cons, kept, copied] using tail.cons item.2
  exact aux _ (frame_raw_shape 20 A)

/-- The copied options of a sender-valid area, padded with zeros, are
sender-valid: each is an option of the area, in order. -/
theorem copied_sender (A : List UInt8) (hA : A.length ≤ 40)
    (valid : ∀ e, ¬ Ipv4OptionsError A e true) (n : Nat) :
    ∀ e, ¬ Ipv4OptionsError (copiedArea A ++ List.replicate n 0) e true := by
  obtain ⟨framed, clear, apart, _⟩ := sender_options_facts A valid
  obtain ⟨outFrame, outItems, outPadding⟩ := copied_list_frame _ (copied_bytes A hA framed) n 20
  have sub := copied_raw_sublist A hA framed
  have rawClear : ∀ raw ∈ (frameIpv4Options 20 A).items.map Prod.snd,
      ∀ pos, ipv4OptionErrors pos raw true = [] := by
    intro raw member pos
    obtain ⟨⟨p, r⟩, hin, same⟩ := List.mem_map.mp member
    dsimp only at same
    subst raw
    exact option_error_position p pos r true (clear (p, r) hin)
  have rawApart : ((frameIpv4Options 20 A).items.map Prod.snd).Pairwise
      (fun a b => SenderApart (decodeIpv4Option a) (decodeIpv4Option b)) := by
    simpa only [List.pairwise_map] using apart
  apply sender_options_no_errors _ outFrame
  · intro item member
    have rawMember : item.2 ∈ (frameIpv4Options 20 (copiedArea A ++ List.replicate n 0)).items.map
        Prod.snd := List.mem_map.mpr ⟨item, member, rfl⟩
    unfold copiedArea at rawMember
    rw [outItems] at rawMember
    rcases List.mem_append.mp rawMember with copied | ending
    · exact rawClear item.2 (sub.subset copied) item.1
    · split_ifs at ending with zero
      · cases ending
      · simp only [List.mem_singleton] at ending
        rw [ending]
        rfl
  · apply (List.pairwise_map (f := Prod.snd)
      (R := fun a b => SenderApart (decodeIpv4Option a) (decodeIpv4Option b))).mp
    rw [outItems]
    have kept := rawApart.sublist sub
    split_ifs with zero
    · simpa using kept
    · rw [List.pairwise_append]
      refine ⟨kept, by simp, ?_⟩
      intro a _ b member
      simp only [List.mem_singleton] at member
      subst b
      simp [SenderApart, decodeIpv4Option, FictionetSpec.Ip.Ipv4Option.onceKind,
        FictionetSpec.Ip.Ipv4Option.isSourceRoute]
  · intro index inside
    rw [outPadding] at inside ⊢
    have bound : index < n - 1 := by simpa using inside
    simp [byteAt, bound]

end IpSpec

namespace IpRust
open Aeneas Aeneas.Std Result fictionet_engine_ip
open FictionetSpec.Ip (frameIpv4Options byteAt)
open TableProofs (ok_of_spec)

private theorem octets_take_copy (l : List U8) (n : Nat) :
    octets (l.take n) = (octets l).take n := List.map_take

private theorem octets_drop_copy (l : List U8) (n : Nat) :
    octets (l.drop n) = (octets l).drop n := List.map_drop

private theorem octets_append_copy (a b : List U8) :
    octets (a ++ b) = octets a ++ octets b := List.map_append

private theorem byteAt_first_copy (a : UInt8) (l : List UInt8) :
    byteAt (a :: l) 0 = a.toNat := rfl

private theorem take_set_next (l : List U8) (n : Nat) (v : U8) (inside : n < l.length) :
    (l.set n v).take (n + 1) = l.take n ++ [v] := by
  rw [List.take_succ_eq_append_getElem (by simpa using inside),
    List.take_set_of_le (by omega), List.getElem_set_self]

private theorem copied_copy_loop (first : Array U8 72#usize) (stop : Usize)
    (stop60 : stop.val ≤ 60) :
    ∀ distance (out : Array U8 40#usize) (n k : Usize),
      stop.val - k.val = distance → k.val ≤ stop.val →
      n.val + (stop.val - k.val) ≤ 40 →
      ∃ out' n', send.copied_options_loop0_loop0 first out n stop k = ok (out', n') ∧
        n'.val = n.val + (stop.val - k.val) ∧
        out'.val.take n'.val = out.val.take n.val ++
          (first.val.drop k.val).take (stop.val - k.val) := by
  intro distance
  induction distance using Nat.strong_induction_on with
  | _ distance ih =>
    intro out n k hd kle budget
    unfold send.copied_options_loop0_loop0
    by_cases go : k < stop
    · have kv : k.val < stop.val := (UScalar.lt_equiv _ _).mp go
      have room : n < 40#usize := by scalar_tac
      rw [ite_yes go, ite_yes room]
      obtain ⟨v, hv, hvv⟩ := index_ok first k (by scalar_tac)
      obtain ⟨out1, hout1, out1v⟩ := ok_of_spec
        (Array.update_spec out n v (by scalar_tac))
      obtain ⟨n1, hn1, n1v⟩ := ok_of_spec
        (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have nv : n1.val = n.val + 1 := by scalar_tac
      have kv1 : k1.val = k.val + 1 := by scalar_tac
      rw [hv, bind_ok, hout1, bind_ok, hn1, bind_ok, hk1, bind_ok]
      simp only [bind_ok]
      obtain ⟨out', n', call, count, written⟩ := ih (stop.val - k1.val) (by omega)
        out1 n1 k1 rfl (by omega) (by omega)
      refine ⟨out', n', call, by omega, ?_⟩
      have inside : k.val < first.val.length := by scalar_tac
      have vi : first.val[k.val] = v := by
        exact (List.getElem?_eq_some_iff.mp hvv).2
      rw [written, out1v, Array.set_val_eq, nv,
        take_set_next _ _ _ (by scalar_tac),
        List.drop_eq_getElem_cons (by scalar_tac : k.val < first.val.length), vi]
      have amount : stop.val - k.val = (stop.val - k1.val) + 1 := by omega
      rw [amount, List.take_succ_cons, kv1, List.append_assoc]
      rfl
    · have kv : stop.val ≤ k.val := by scalar_tac
      refine ⟨out, n, by simp [go], by omega, ?_⟩
      simp [Nat.sub_eq_zero_of_le kv]

private theorem copied_outer_done (first : Array U8 72#usize) (e : Usize)
    (out : Array U8 40#usize) (n : Usize) :
    send.copied_options_loop0 first e out n e = ok (out, n) := by
  unfold send.copied_options_loop0
  simp

private theorem copied_outer_loop (first : Array U8 72#usize) (e : Usize)
    (e60 : e.val ≤ 60) (fuel : Nat) (out : Array U8 40#usize) (n cursor : Usize)
    (atEnd : cursor.val ≤ e.val)
    (enough : (area (octets first.val) e.val cursor.val).length ≤ fuel)
    (budget : n.val + (e.val - cursor.val) ≤ 40)
    (framed : (frameIpv4Options cursor.val (area (octets first.val) e.val cursor.val)).error = none) :
    ∃ out' n', send.copied_options_loop0 first e out n cursor = ok (out', n') ∧
      n'.val ≤ n.val + (e.val - cursor.val) ∧
      octets (out'.val.take n'.val) = octets (out.val.take n.val) ++
        (((IpSpec.optionList fuel (area (octets first.val) e.val cursor.val)).filter
          (fun o => byteAt o 0 / 128 == 1)).flatten) := by
  have headerLength : e.val ≤ (octets first.val).length := by simp [octets]; omega
  induction fuel generalizing out n cursor with
  | zero =>
    have al := area_length (octets first.val) e.val cursor.val headerLength
    have ae : cursor = e := UScalar.eq_of_val_eq (by omega)
    subst cursor
    refine ⟨out, n, copied_outer_done first e out n, by omega, ?_⟩
    rw [area_nil (octets first.val) e.val e.val (by omega)]
    simp [IpSpec.optionList]
  | succ fuel ih =>
    by_cases lt : cursor.val < e.val
    · have go : cursor < e := (UScalar.lt_equiv _ _).mpr lt
      have harea := area_cons (octets first.val) e.val cursor.val lt headerLength
      obtain ⟨kind, hkind, kindAt⟩ := index_ok first cursor (by scalar_tac)
      have kindNat : (octets first.val)[cursor.val].toNat = kind.val := by
        rw [byteAt_head _ _ (by simp [octets]; omega)]
        simp [byteAt, octets, List.getElem?_map, kindAt, octet_toNat]
      unfold send.copied_options_loop0
      rw [ite_yes go, hkind, bind_ok]
      by_cases zero : (octets first.val)[cursor.val].toNat = 0
      · have k0 : kind = 0#u8 := UScalar.eq_of_val_eq (by simpa [← kindNat] using zero)
        refine ⟨out, n, ?_, by omega, ?_⟩
        · simp [k0, copied_outer_done]
        · simp [harea, IpSpec.optionList, zero]
      · have k0 : kind ≠ 0#u8 := by intro h; subst kind; simp at kindNat; omega
        rw [ite_no k0]
        by_cases one : (octets first.val)[cursor.val].toNat = 1
        · have k1 : kind = 1#u8 := UScalar.eq_of_val_eq (by simpa [← kindNat] using one)
          obtain ⟨at1, hat1, at1v⟩ := ok_of_spec
            (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
          have av : at1.val = cursor.val + 1 := by scalar_tac
          have tailFrame : (frameIpv4Options at1.val
              (area (octets first.val) e.val at1.val)).error = none := by
            rw [harea, frameIpv4Options.eq_def] at framed
            simpa only [zero, one, Nat.one_ne_zero, ite_false, ite_true, av] using framed
          obtain ⟨out', n', call, count, written⟩ := ih out n at1 (by omega)
            (by rw [area_length _ _ _ headerLength];
                rw [area_length _ _ _ headerLength] at enough; omega)
            (by omega) tailFrame
          refine ⟨out', n', ?_, by omega, ?_⟩
          · simpa [k1, hat1] using call
          · simpa only [harea, IpSpec.optionList, zero, one, Nat.one_ne_zero,
              ite_false, ite_true, av] using written
        · have k1 : kind ≠ 1#u8 := by intro h; subst kind; simp at kindNat; omega
          rw [ite_no k1]
          have more : cursor.val + 1 < e.val := by
            by_contra short
            have empty : area (octets first.val) e.val (cursor.val + 1) = [] :=
              area_nil _ _ _ (by omega)
            rw [harea, empty, frameIpv4Options.eq_def] at framed
            simp only [zero, one, ite_false] at framed
            cases framed
          have harea1 := area_cons (octets first.val) e.val (cursor.val + 1) more headerLength
          have lenFits : ¬ ((octets first.val)[cursor.val + 1].toNat < 2 ∨
              (octets first.val)[cursor.val + 1].toNat - 2 >
                (area (octets first.val) e.val (cursor.val + 1 + 1)).length) := by
            intro bad
            rw [harea, harea1, frameIpv4Options.eq_def] at framed
            simp only [zero, one, ite_false, bad, ite_true] at framed
            cases framed
          have dataLength := area_length (octets first.val) e.val (cursor.val + 1 + 1) headerLength
          obtain ⟨at1, hat1, at1v⟩ := ok_of_spec
            (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
          have av : at1.val = cursor.val + 1 := by scalar_tac
          obtain ⟨lenByte, hlenByte, lenAt⟩ := index_ok first at1 (by scalar_tac)
          have lenNat : (octets first.val)[cursor.val + 1].toNat = lenByte.val := by
            rw [byteAt_head _ _ (by simp [octets]; omega)]
            simp [byteAt, octets, List.getElem?_map, ← av, lenAt, octet_toNat]
          let len := UScalar.cast .Usize lenByte
          have lenv : len.val = lenByte.val := U8.cast_Usize_val_eq lenByte
          have len2 : 2 ≤ len.val := by omega
          have fits : cursor.val + len.val ≤ e.val := by omega
          obtain ⟨stop, hstop, stopv⟩ := ok_of_spec
            (Usize.add_spec (x := cursor) (y := len) (by scalar_tac))
          have sv : stop.val = cursor.val + len.val := by scalar_tac
          have tailArea : (area (octets first.val) e.val (cursor.val + 1 + 1)).drop
              ((octets first.val)[cursor.val + 1].toNat - 2) =
                area (octets first.val) e.val stop.val := by
            rw [area_drop]
            congr 1
            omega
          have tailFrame : (frameIpv4Options stop.val
              (area (octets first.val) e.val stop.val)).error = none := by
            rw [harea, harea1, frameIpv4Options.eq_def] at framed
            simp only [zero, one, ite_false, lenFits] at framed
            rw [tailArea] at framed
            simpa only [lenNat, ← lenv, ← sv] using framed
          have tailFuel : (area (octets first.val) e.val stop.val).length ≤ fuel := by
            rw [area_length _ _ _ headerLength]
            rw [area_length _ _ _ headerLength] at enough
            omega
          have stopChoice : ¬ ((len < 2#usize) || (stop > e)) = true := by scalar_tac
          rw [hat1, bind_ok, hlenByte, bind_ok]
          simp only [lift, bind_ok]
          rw [hstop, bind_ok]
          change (∃ out' n', (do
            let stop ← if (len < 2#usize) || (stop > e) then ok e else ok stop
            if kind >= 128#u8 then do
              let (out1, n1) ← send.copied_options_loop0_loop0 first out n stop cursor
              send.copied_options_loop0 first e out1 n1 stop
            else send.copied_options_loop0 first e out n stop) = ok (out', n') ∧ _)
          rw [ite_no stopChoice, bind_ok]
          by_cases copied : kind >= 128#u8
          · rw [ite_yes copied]
            obtain ⟨out1, n1, copyCall, copyCount, copyBytes⟩ := copied_copy_loop first stop
              (by omega) _ out n cursor rfl (by omega) (by omega)
            obtain ⟨out', n', call, count, written⟩ := ih out1 n1 stop (by omega) tailFuel
              (by omega) tailFrame
            refine ⟨out', n', ?_, by omega, ?_⟩
            · rw [copyCall]
              simp only [bind_ok]
              exact call
            · have copyFlag : ((octets first.val)[cursor.val].toNat / 128 == 1) = true := by
                have kb := kind.hBounds
                simp at kb
                have cv : 128 ≤ kind.val := by scalar_tac
                simp only [kindNat, beq_iff_eq]
                omega
              have copiedPart : octets ((first.val.drop cursor.val).take (stop.val - cursor.val)) =
                  (octets first.val)[cursor.val] :: (octets first.val)[cursor.val + 1] ::
                    (area (octets first.val) e.val (cursor.val + 1 + 1)).take
                      ((octets first.val)[cursor.val + 1].toNat - 2) := by
                have cut : (area (octets first.val) e.val cursor.val).take (stop.val - cursor.val) =
                    ((octets first.val).drop cursor.val).take (stop.val - cursor.val) := by
                  simp only [area, List.drop_take, List.take_take]
                  congr 1
                  omega
                rw [octets_take_copy, octets_drop_copy, ← cut, harea, harea1]
                have amount : stop.val - cursor.val =
                    ((octets first.val)[cursor.val + 1].toNat - 2) + 1 + 1 := by omega
                rw [amount, List.take_succ_cons, List.take_succ_cons]
              rw [written, copyBytes, octets_append_copy, copiedPart]
              simp only [harea, harea1, IpSpec.optionList, zero, one, ite_false,
                List.filter_cons, byteAt_first_copy, copyFlag, ite_true, List.flatten_cons, tailArea,
                List.append_assoc]
          · rw [ite_no copied]
            obtain ⟨out', n', call, count, written⟩ := ih out n stop (by omega) tailFuel
              (by omega) tailFrame
            refine ⟨out', n', call, by omega, ?_⟩
            have copyFlag : ((octets first.val)[cursor.val].toNat / 128 == 1) = false := by
              have cv : kind.val < 128 := by scalar_tac
              simp only [kindNat, beq_eq_false_iff_ne]
              omega
            simpa only [harea, harea1, IpSpec.optionList, zero, one, ite_false,
              List.filter_cons, byteAt_first_copy, copyFlag, Bool.false_eq_true,
              tailArea] using written
    · have ae : cursor = e := UScalar.eq_of_val_eq (by omega)
      subst cursor
      refine ⟨out, n, copied_outer_done first e out n, by omega, ?_⟩
      rw [area_nil (octets first.val) e.val e.val (by omega)]
      simp [IpSpec.optionList]

/-- `copied_options` on a header written up to `e` whose option area frames:
the copied options of that area. -/
theorem copied_options_spec (first : Array U8 72#usize) (e : Usize) (e20 : 20 ≤ e.val)
    (e60 : e.val ≤ 60)
    (framed : (frameIpv4Options 20 (((octets first.val).take e.val).drop 20)).error = none) :
    ∃ out n, send.copied_options first e = ok (out, n) ∧ n.val ≤ 40 ∧
      octets (out.val.take n.val) = IpSpec.copiedArea (((octets first.val).take e.val).drop 20) := by
  obtain ⟨out, n, call, count, written⟩ := copied_outer_loop first e e60 40
    (Array.repeat 40#usize 0#u8) 0#usize 20#usize (by simpa using e20)
    (by simp [area, octets]; omega) (by scalar_tac) framed
  refine ⟨out, n, call, by scalar_tac, ?_⟩
  simpa [IpSpec.copiedArea, area, octets] using written

end IpRust

#print axioms IpSpec.copiedOptions4_eq
#print axioms IpSpec.optionList_copied
#print axioms IpSpec.stampArea_copied
#print axioms IpSpec.copied_sender
#print axioms IpRust.copied_options_spec
