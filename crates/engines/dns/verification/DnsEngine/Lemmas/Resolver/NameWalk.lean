import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.DomainNames.FoldCase
import DnsEngine.Effect.Message.Compared
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Message.LabelIs
import DnsEngine.Effect.Message.NameAs
import DnsEngine.Lemmas.Names.Wire

/-! # The walks of `label_is` and `name_is`, against `rfc/dns`

`label_walk_folds`: the walk of `message::Message::label_is` over a label
(`DnsEffect.Message.LabelWalk`) answers whether every octet matches ours,
case folded. `name_walk_canon`: the walk of `name_is`
(`DnsEffect.Message.NameWalk`) over an uncompressed name answers whether it
is our name, case folded (`Dns.Name.canon`, RFC 1035 2.3.3). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsNameWire

namespace DnsEngineReply

variable {B : Type} {R : Std.Usize}

/-- The walk of `label_is` over a label (`Message.LabelWalk`) from octet `k`:
true exactly when every octet from `k` on matches ours, case folded. -/
theorem label_walk_folds (here : Std.Usize) (a : Array Std.U8 255#usize)
    (mine : Std.Usize) (bytes : Slice Std.U8) (tag : Std.U8)
    (hHere : here.val + tag.val < bytes.length)
    (hMine : mine.val + tag.val < 255) :
    ∀ (rem : Nat) (k : Std.Usize), k.val + rem = tag.val + 1 →
      ∃ b, DnsEffect.Message.LabelWalk bytes here a mine .Folded tag k b ∧
        (b = true ↔ ∀ j, k.val ≤ j → ∀ (hj2 : j ≤ tag.val),
          Dns.foldCase (u8ToByte (bytes.val[here.val + j]'(by change here.val + j < bytes.length; omega))) =
          Dns.foldCase (u8ToByte (a.val[mine.val + j]'(by rw [a.property]; change mine.val + j < 255; omega)))) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk
    refine ⟨true, .done (by omega), ?_⟩
    exact ⟨fun _ _ hj1 hj2 => by omega, fun _ => rfl⟩
  | succ rem ih =>
    intro k hk
    have hkle : k.val ≤ tag.val := by omega
    obtain ⟨i1, -, hi1v⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.add_spec (x := here) (y := k) (by scalar_tac))
    have hoct := DnsEffect.Message.octet_of_lt (bytes := bytes) (at_ := i1) (by omega)
    simp only [hi1v] at hoct
    obtain ⟨th, hth, hth_eq⟩ : ∃ r, message.compared
        (bytes.val[here.val + k.val]'(by change here.val + k.val < bytes.length; omega)) .Folded = ok r ∧
        u8ToByte r = Dns.foldCase
          (u8ToByte (bytes.val[here.val + k.val]'(by change here.val + k.val < bytes.length; omega))) :=
      ⟨_, DnsEffect.Message.compared_eq _ .Folded, foldCase_byte _⟩
    obtain ⟨i3, -, hi3v⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.add_spec (x := mine) (y := k) (by scalar_tac))
    have hidx_lt : mine.val + k.val < a.val.length := by rw [a.property]; change mine.val + k.val < 255; omega
    obtain ⟨ou, hou, hou_eq⟩ : ∃ r, message.compared
        (a.val[mine.val + k.val]'hidx_lt) .Folded = ok r ∧
        u8ToByte r = Dns.foldCase (u8ToByte (a.val[mine.val + k.val]'hidx_lt)) :=
      ⟨_, DnsEffect.Message.compared_eq _ .Folded, foldCase_byte _⟩
    have hours : DnsEffect.Message.Ours a .Folded i3 ou :=
      .inside (by omega) (by rw [hi3v]; exact List.getElem?_eq_getElem hidx_lt) hou
    by_cases hne : th = ou
    · subst hne
      obtain ⟨k1, -, hk1v⟩ := DnsEffect.Lib.ok_of_spec
          (UScalar.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      obtain ⟨b, hb, hbiff⟩ := ih k1 (by simp at hk1v; omega)
      refine ⟨b, .same hkle hi1v hoct hth hi3v hours (by simpa using hk1v) hb, ?_⟩
      rw [hbiff]
      constructor
      · intro hall j hj1 hj2
        by_cases hjk : j = k.val
        · subst hjk
          rw [← hth_eq, ← hou_eq]
        · exact hall j (by simp at hk1v; omega) hj2
      · intro hall j hj1 hj2
        exact hall j (by simp at hk1v; omega) hj2
    · refine ⟨false, .differ hkle hi1v hoct hth hi3v hours hne, ?_⟩
      constructor
      · intro hf; cases hf
      · intro hall
        have hkj := hall k.val (le_refl _) (by omega)
        rw [← hth_eq, ← hou_eq] at hkj
        have hval : th.val = ou.val := by
          have := congrArg UInt8.toNat hkj
          simpa [u8ToByte_toNat] using this
        exact False.elim (hne (UScalar.eq_of_val_eq hval))

/-- The walk of `name_is` (`Message.NameWalk`) over an uncompressed name
`rName` against our name `qName`: true exactly when the two are the same name,
case folded. -/
theorem name_walk_canon
    (octInst : message.Octets B) (msg : message.Message B R)
    (bytes : Slice Std.U8) (nm : names.Name)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hNmLen : nm.len.val ≤ 255) :
    ∀ (rName qName : Dns.Name) (here mine fuel : Std.Usize),
      (∀ l ∈ rName, Dns.Label.Valid l) →
      (∀ l ∈ qName, Dns.Label.Valid l) →
      ((bytes.val.drop here.val).take (Dns.Name.flat rName).length).map u8ToByte = Dns.Name.flat rName →
      here.val + (Dns.Name.flat rName).length ≤ bytes.length →
      ((nm.wire.val.take nm.len.val).drop mine.val).map u8ToByte = Dns.Name.flat qName →
      rName.length + 1 ≤ fuel.val →
      ∃ b, DnsEffect.Message.NameWalk octInst msg nm .Folded bytes here mine fuel b ∧
        (b = true ↔ Dns.Name.canon rName = Dns.Name.canon qName) := by
  intro rName
  induction rName with
  | nil =>
    intro qName here mine fuel _ hVQ hBR hFit hWQ hFuel
    have hflat0 : Dns.Name.flat [] = [0] := rfl
    rw [hflat0] at hBR hFit
    have hHereLt : here.val < bytes.val.length := by change here.val < bytes.length; simp at hFit; omega
    have hoctH : message.octet bytes here = ok (bytes.val[here.val]'hHereLt) :=
      DnsEffect.Message.octet_of_lt (by change here.val < bytes.val.length; exact hHereLt)
    have hTag0 : bytes.val[here.val]'hHereLt = 0#u8 := by
      simp only [List.length_singleton] at hBR
      have h1 : ((bytes.val.drop here.val).take 1).map u8ToByte = [u8ToByte (bytes.val[here.val]'hHereLt)] := by
        rw [List.drop_eq_getElem_cons hHereLt, List.take_succ_cons, List.take_zero]; rfl
      rw [h1] at hBR
      have h0 : u8ToByte (bytes.val[here.val]'hHereLt) = 0 := List.head_eq_of_cons_eq hBR
      exact UScalar.eq_of_val_eq (by simpa [u8ToByte_toNat] using congrArg UInt8.toNat h0)
    have hMineLt : mine.val < nm.len.val := by
      have hlen_eq := congrArg List.length hWQ
      simp [List.length_map, List.length_drop, List.length_take, nm.wire.property] at hlen_eq
      have hpos : 0 < (Dns.Name.flat qName).length := by
        cases qName <;> simp [Dns.Name.flat]
      omega
    have hMine255 : mine.val < 255 := by omega
    have hMineWireLt : mine.val < nm.wire.val.length := by rw [nm.wire.property]; exact hMine255
    have hOursM : nm.wire.val[mine.val]? = some (nm.wire.val[mine.val]'hMineWireLt) :=
      List.getElem?_eq_getElem hMineWireLt
    have hHeadQ : ((nm.wire.val.take nm.len.val).drop mine.val).head? =
        some (nm.wire.val[mine.val]'hMineWireLt) := by
      have hlt : mine.val < (nm.wire.val.take nm.len.val).length := by
        simp [List.length_take, nm.wire.property]; omega
      rw [List.drop_eq_getElem_cons hlt, List.head?_cons, List.getElem_take]
    cases qName with
    | nil =>
      have hWire0 : nm.wire.val[mine.val]'hMineWireLt = 0#u8 := by
        have hhd := congrArg List.head? hWQ
        rw [List.head?_map, hHeadQ] at hhd
        simp [Dns.Name.flat] at hhd
        exact UScalar.eq_of_val_eq (by simpa [u8ToByte_toNat] using congrArg UInt8.toNat hhd)
      rw [hTag0] at hoctH
      rw [hWire0] at hOursM
      have hlbl : message.Message.label_is octInst msg here nm mine .Folded = ok true :=
        (DnsEffect.Message.label_is_effect octInst msg here nm mine .Folded true).mpr
          (.walk hoct hMineLt hoctH hOursM (.done (by decide)))
      refine ⟨true, .root (by scalar_tac) hoctH hlbl, ?_⟩
      simp [Dns.Name.canon]
    | cons l ls =>
      have hlV := hVQ l (List.mem_cons_self ..)
      have hWireNe : nm.wire.val[mine.val]'hMineWireLt ≠ 0#u8 := by
        have hhd := congrArg List.head? hWQ
        rw [List.head?_map, hHeadQ, name_flat_cons] at hhd
        simp at hhd
        intro heq
        have h0 := congrArg UInt8.toNat hhd
        rw [heq] at h0
        have hlt256 : l.length < 256 := by have := hlV.2; omega
        have hmod : l.length.toUInt8.toNat = l.length := by
          simp [Nat.toUInt8, Nat.mod_eq_of_lt hlt256]
        rw [hmod] at h0
        have : (u8ToByte 0#u8).toNat = 0 := rfl
        have := hlV.1; omega
      rw [hTag0] at hoctH
      have hlbl : message.Message.label_is octInst msg here nm mine .Folded = ok false :=
        (DnsEffect.Message.label_is_effect octInst msg here nm mine .Folded false).mpr
          (.otherLength hoct hMineLt hoctH hOursM hWireNe)
      refine ⟨false, .differ (by scalar_tac) hoctH (by decide) hlbl, ?_⟩
      simp [Dns.Name.canon]
  | cons l1 ls1 ih =>
    intro qName here mine fuel hVR hVQ hBR hFit hWQ hFuel
    have hl1V := hVR l1 (List.mem_cons_self ..)
    have hlt1 : l1.length < 256 := by have := hl1V.2; omega
    have hmod1 : l1.length.toUInt8.toNat = l1.length := by
      simp [Nat.toUInt8, Nat.mod_eq_of_lt hlt1]
    obtain ⟨fuel1, -, hfuel1v, -⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac))
    have hLenFlat1 : (Dns.Name.flat (l1 :: ls1)).length = 1 + l1.length + (Dns.Name.flat ls1).length := by
      rw [name_flat_cons]; simp; omega
    have hHereLt : here.val < bytes.val.length := by
      change here.val < bytes.length; omega
    have hoctH : message.octet bytes here = ok (bytes.val[here.val]'hHereLt) :=
      DnsEffect.Message.octet_of_lt (by change here.val < bytes.val.length; exact hHereLt)
    set tag := bytes.val[here.val]'hHereLt
    have hTagVal : tag.val = l1.length := by
      have hhd := congrArg List.head? hBR
      have hTakePos : 0 < (Dns.Name.flat (l1 :: ls1)).length := by omega
      have hDropHead : ((bytes.val.drop here.val).take (Dns.Name.flat (l1 :: ls1)).length).head? = some tag := by
        cases hlen : (Dns.Name.flat (l1 :: ls1)).length with
        | zero => omega
        | succ m =>
          rw [List.drop_eq_getElem_cons hHereLt, List.take_succ_cons, List.head?_cons]
      rw [List.head?_map, hDropHead, name_flat_cons] at hhd
      simp at hhd
      have := congrArg UInt8.toNat hhd
      rwa [u8ToByte_toNat, hmod1] at this
    have hTagLt : tag.val < 192 := by have := hl1V.2; omega
    have hNotZero : tag ≠ 0#u8 := by
      intro h; have : tag.val = 0 := by rw [h]; rfl
      have := hl1V.1; omega
    have hMineLt : mine.val < nm.len.val := by
      have hlen_eq := congrArg List.length hWQ
      simp [List.length_map, List.length_drop, List.length_take, nm.wire.property] at hlen_eq
      have hpos : 0 < (Dns.Name.flat qName).length := by
        cases qName <;> simp [Dns.Name.flat]
      omega
    have hMine255 : mine.val < 255 := by omega
    have hMineWireLt : mine.val < nm.wire.val.length := by rw [nm.wire.property]; exact hMine255
    have hOursM : nm.wire.val[mine.val]? = some (nm.wire.val[mine.val]'hMineWireLt) :=
      List.getElem?_eq_getElem hMineWireLt
    have hHeadQ : ((nm.wire.val.take nm.len.val).drop mine.val).head? =
        some (nm.wire.val[mine.val]'hMineWireLt) := by
      have hlt : mine.val < (nm.wire.val.take nm.len.val).length := by
        simp [List.length_take, nm.wire.property]; omega
      rw [List.drop_eq_getElem_cons hlt, List.head?_cons, List.getElem_take]
    cases qName with
    | nil =>
      have hWire0 : nm.wire.val[mine.val]'hMineWireLt = 0#u8 := by
        have hhd := congrArg List.head? hWQ
        rw [List.head?_map, hHeadQ] at hhd
        simp [Dns.Name.flat] at hhd
        exact UScalar.eq_of_val_eq (by simpa [u8ToByte_toNat] using congrArg UInt8.toNat hhd)
      have hNeTag : nm.wire.val[mine.val]'hMineWireLt ≠ tag := by
        rw [hWire0]; exact hNotZero.symm
      have hlbl : message.Message.label_is octInst msg here nm mine .Folded = ok false :=
        (DnsEffect.Message.label_is_effect octInst msg here nm mine .Folded false).mpr
          (.otherLength hoct hMineLt hoctH hOursM hNeTag)
      refine ⟨false, .differ (by scalar_tac) hoctH hTagLt hlbl, ?_⟩
      simp [Dns.Name.canon]
    | cons l2 ls2 =>
      have hl2V := hVQ l2 (List.mem_cons_self ..)
      have hlt2 : l2.length < 256 := by have := hl2V.2; omega
      have hmod2 : l2.length.toUInt8.toNat = l2.length := by
        simp [Nat.toUInt8, Nat.mod_eq_of_lt hlt2]
      have hWireVal : (nm.wire.val[mine.val]'hMineWireLt).val = l2.length := by
        have hhd := congrArg List.head? hWQ
        rw [List.head?_map, hHeadQ, name_flat_cons] at hhd
        simp at hhd
        have := congrArg UInt8.toNat hhd
        rwa [u8ToByte_toNat, hmod2] at this
      by_cases hLenEq : l1.length = l2.length
      · have hWireEq : nm.wire.val[mine.val]'hMineWireLt = tag :=
          UScalar.eq_of_val_eq (by omega)
        have hLenFlat2 : (Dns.Name.flat (l2 :: ls2)).length = 1 + l2.length + (Dns.Name.flat ls2).length := by
          rw [name_flat_cons]; simp; omega
        have hMineFit : mine.val + tag.val < 255 := by
          have hlen_eq := congrArg List.length hWQ
          simp [List.length_map, List.length_drop, List.length_take, nm.wire.property] at hlen_eq
          have hpos2 : 0 < (Dns.Name.flat ls2).length := by cases ls2 <;> simp [Dns.Name.flat]
          omega
        have hHereFit : here.val + tag.val < bytes.length := by
          have hpos1 : 0 < (Dns.Name.flat ls1).length := by cases ls1 <;> simp [Dns.Name.flat]
          omega
        obtain ⟨bl, hbl, hbl_iff⟩ := label_walk_folds here nm.wire mine bytes tag
          hHereFit hMineFit tag.val 1#usize (by simp; omega)
        rw [hWireEq] at hOursM
        have hlbl : message.Message.label_is octInst msg here nm mine .Folded = ok bl :=
          (DnsEffect.Message.label_is_effect octInst msg here nm mine .Folded bl).mpr
            (.walk hoct hMineLt hoctH hOursM hbl)
        have hBytesElem : ∀ j (hj : j < l1.length),
            u8ToByte (bytes.val[here.val + 1 + j]'(by change here.val + 1 + j < bytes.length; omega)) = l1[j]'hj := by
          intro j hj
          have hget := congrArg (fun xs => xs[1 + j]?) hBR
          have hj_flat : 1 + j < (Dns.Name.flat (l1 :: ls1)).length := by omega
          have hblen : bytes.val.length = bytes.length := rfl
          have h_lhs : (((bytes.val.drop here.val).take (Dns.Name.flat (l1 :: ls1)).length).map u8ToByte)[1 + j]? =
              some (u8ToByte (bytes.val[here.val + 1 + j]'(by omega))) := by
            rw [List.getElem?_map, List.getElem?_take_of_lt hj_flat, List.getElem?_drop,
              show here.val + (1 + j) = here.val + 1 + j by omega,
              List.getElem?_eq_getElem (by omega)]
            rfl
          have h_rhs : (Dns.Name.flat (l1 :: ls1))[1 + j]? = some (l1[j]'hj) := by
            rw [name_flat_cons, show 1 + j = j + 1 by omega, List.getElem?_cons_succ,
              List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
          rw [h_lhs, h_rhs] at hget
          exact Option.some.inj hget
        have hWireElem : ∀ j (hj : j < l2.length),
            u8ToByte (nm.wire.val[mine.val + 1 + j]'(by rw [nm.wire.property]; change mine.val + 1 + j < 255; omega)) = l2[j]'hj := by
          intro j hj
          have hget := congrArg (fun xs => xs[1 + j]?) hWQ
          have hlen_eq := congrArg List.length hWQ
          simp [List.length_map, List.length_drop, List.length_take, nm.wire.property] at hlen_eq
          have hlt_nm : mine.val + 1 + j < nm.len.val := by omega
          have hlt_w : mine.val + 1 + j < nm.wire.val.length := by rw [nm.wire.property]; change mine.val + 1 + j < 255; omega
          have h_lhs : (((nm.wire.val.take nm.len.val).drop mine.val).map u8ToByte)[1 + j]? =
              some (u8ToByte (nm.wire.val[mine.val + 1 + j]'hlt_w)) := by
            rw [List.getElem?_map, List.getElem?_drop,
              show mine.val + (1 + j) = mine.val + 1 + j by omega,
              List.getElem?_take_of_lt hlt_nm, List.getElem?_eq_getElem hlt_w]
            rfl
          have h_rhs : (Dns.Name.flat (l2 :: ls2))[1 + j]? = some (l2[j]'hj) := by
            rw [name_flat_cons, show 1 + j = j + 1 by omega, List.getElem?_cons_succ,
              List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
          rw [h_lhs, h_rhs] at hget
          exact Option.some.inj hget
        have hLblEqIff : bl = true ↔ l1.map Dns.foldCase = l2.map Dns.foldCase := by
          rw [hbl_iff]
          constructor
          · intro hall
            apply List.ext_getElem (by simp [hLenEq])
            intro j hj1 hj2
            simp only [List.length_map] at hj1 hj2
            simp only [List.getElem_map]
            have hstep := hall (1 + j) (by simp) (by omega)
            have h1 := hBytesElem j hj1
            have h2 := hWireElem j hj2
            have ha1 : here.val + (1 + j) = here.val + 1 + j := by omega
            have ha2 : mine.val + (1 + j) = mine.val + 1 + j := by omega
            simp only [ha1, ha2, h1, h2] at hstep
            exact hstep
          · intro hmap j hj1 hj2
            have hj' : j - 1 < l1.length := by simp at hj1; omega
            have hj2' : j - 1 < l2.length := by omega
            have h1 := hBytesElem (j - 1) hj'
            have h2 := hWireElem (j - 1) hj2'
            have heq := congrArg (fun xs => xs[j - 1]?) hmap
            simp [List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj2'] at heq
            have hidx1 : here.val + j = here.val + 1 + (j - 1) := by simp at hj1; omega
            have hidx2 : mine.val + j = mine.val + 1 + (j - 1) := by simp at hj1; omega
            simp only [hidx1, hidx2]
            rw [h1, h2, heq]
        cases bl with
        | false =>
          refine ⟨false, .differ (by scalar_tac) hoctH hTagLt hlbl, ?_⟩
          constructor
          · intro h; cases h
          · intro hcanon
            simp only [Dns.Name.canon, Dns.Label.canon, List.map_cons, List.cons.injEq] at hcanon
            exact absurd (hLblEqIff.mpr hcanon.1) (by decide)
        | true =>
          have hL1EqL2 : l1.map Dns.foldCase = l2.map Dns.foldCase := hLblEqIff.mp rfl
          obtain ⟨step, -, hstepv⟩ := DnsEffect.Lib.ok_of_spec
              (UScalar.add_spec (x := (UScalar.cast .Usize tag)) (y := 1#usize) (by scalar_tac))
          have hstep_eq : step.val = tag.val + 1 := by simp at hstepv; scalar_tac
          obtain ⟨here1, -, hhere1v⟩ := DnsEffect.Lib.ok_of_spec
              (UScalar.add_spec (x := here) (y := step) (by scalar_tac))
          obtain ⟨mine1, -, hmine1v⟩ := DnsEffect.Lib.ok_of_spec
              (UScalar.add_spec (x := mine) (y := step) (by scalar_tac))
          have hBR1 : ((bytes.val.drop here1.val).take (Dns.Name.flat ls1).length).map u8ToByte = Dns.Name.flat ls1 := by
            have hd := congrArg (List.drop (1 + l1.length)) hBR
            rw [← List.map_drop, List.drop_take, List.drop_drop, hLenFlat1, name_flat_cons] at hd
            have hsub1 : 1 + l1.length + (Dns.Name.flat ls1).length - (1 + l1.length) = (Dns.Name.flat ls1).length := by omega
            rw [hsub1, show here.val + (1 + l1.length) = here1.val by omega] at hd
            rw [show 1 + l1.length = l1.length + 1 by omega, List.drop_succ_cons,
              List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append] at hd
            exact hd
          have hWQ1 : ((nm.wire.val.take nm.len.val).drop mine1.val).map u8ToByte = Dns.Name.flat ls2 := by
            have hd := congrArg (List.drop (1 + l2.length)) hWQ
            rw [← List.map_drop, List.drop_drop, name_flat_cons] at hd
            rw [show mine.val + (1 + l2.length) = mine1.val by omega,
              show 1 + l2.length = l2.length + 1 by omega, List.drop_succ_cons,
              List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append] at hd
            exact hd
          obtain ⟨b, hb, hb_iff⟩ := ih ls2 here1 mine1 fuel1
            (fun l hl => hVR l (List.mem_cons_of_mem _ hl))
            (fun l hl => hVQ l (List.mem_cons_of_mem _ hl))
            hBR1 (by omega) hWQ1 (by simp at hFuel hfuel1v; omega)
          refine ⟨b, .next (by simp at hfuel1v; scalar_tac) hoctH hTagLt hNotZero hlbl
            (by omega) (by omega) hb, ?_⟩
          rw [hb_iff]
          simp [Dns.Name.canon, Dns.Label.canon, hL1EqL2]
      · have hWireNe : nm.wire.val[mine.val]'hMineWireLt ≠ tag := by
          intro h; have := congrArg UScalar.val h; omega
        have hlbl : message.Message.label_is octInst msg here nm mine .Folded = ok false :=
          (DnsEffect.Message.label_is_effect octInst msg here nm mine .Folded false).mpr
            (.otherLength hoct hMineLt hoctH hOursM hWireNe)
        refine ⟨false, .differ (by scalar_tac) hoctH hTagLt hlbl, ?_⟩
        constructor
        · intro h; cases h
        · intro hcanon
          simp only [Dns.Name.canon, List.map_cons, List.cons.injEq] at hcanon
          have := congrArg List.length hcanon.1
          simp only [Dns.Label.canon, List.length_map] at this
          exact False.elim (hLenEq this)

end DnsEngineReply
