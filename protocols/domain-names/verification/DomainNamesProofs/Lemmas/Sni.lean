module

public import DomainNamesProofs.Lemmas.Syntax
public import DomainNamesProofs.Lemmas.SniFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameSni

set_option backward.isDefEq.respectTransparency false

local notation "serverInst" => fictionet_proto_domain_names.ServerName.Insts.Fictionet_proto_domain_namesServerNameView

def serverView (n : fictionet_proto_domain_names.ServerName) : DomainNames.ServerName :=
  ⟨n.name_type, n.payload.val⟩

def serverNamesView (ns : Slice fictionet_proto_domain_names.ServerName) : List DomainNames.ServerName :=
  ns.val.map serverView

def bitmap (seen : Array Bool 256#usize) (b : U8) : Bool :=
  seen.val[b.val]'(by have hp := seen.property; have hb := Wire.val_lt b; scalar_tac)

theorem name_type_spec (n : fictionet_proto_domain_names.ServerName) :
    fictionet_proto_domain_names.ServerName.Insts.Fictionet_proto_domain_namesServerNameView.name_type n =
      ok n.name_type := rfl

theorem payload_spec (n : fictionet_proto_domain_names.ServerName) :
    fictionet_proto_domain_names.ServerName.Insts.Fictionet_proto_domain_namesServerNameView.payload n =
      ok n.payload := rfl

theorem sni_payload_valid_spec (kind : U8) (payload : Slice U8) :
    fictionet_proto_domain_names.sni_payload_valid kind payload =
      ok (DomainNameSniFacts.payloadValid ⟨kind, payload.val⟩) := by
  unfold fictionet_proto_domain_names.sni_payload_valid DomainNameSniFacts.payloadValid
  by_cases hk : kind = 0#u8
  · subst kind
    simpa using DomainNameSyntax.sni_host_name_spec payload
  · have hv : kind.val ≠ 0 := by scalar_tac
    simp [hk, hv]

theorem bitmap_set (seen : Array Bool 256#usize) (kind : U8) :
    bitmap (seen.set (UScalar.cast .Usize kind) true) =
      DomainNameSniFacts.mark (bitmap seen) kind := by
  have hcast : (UScalar.cast .Usize kind).val = kind.val := by scalar_tac
  funext b
  simp only [bitmap, Array.set_val_eq, DomainNameSniFacts.mark, hcast]
  by_cases hb : b = kind
  · subst b
    simp
  · have hv : b.val ≠ kind.val := by
      intro he
      exact hb (UScalar.eq_of_val_eq he)
    simp only [List.getElem_set_ne (Ne.symm hv), hb, ↓reduceIte]

theorem sni_list_valid_loop_body_spec (names : Slice fictionet_proto_domain_names.ServerName)
    (seen : Array Bool 256#usize) (total i : Usize) :
    fictionet_proto_domain_names.sni_list_valid_loop.body serverInst names seen total i =
      if h : i.val < names.val.length then
        let n := names.val[i.val]
        if bitmap seen n.name_type then ok (done false)
        else if total.val > 65532 then ok (done false)
        else if n.payload.val.length > 65532 - total.val then ok (done false)
        else if DomainNameSniFacts.payloadValid (serverView n) then do
          let amount ← 3#usize + Slice.len n.payload
          let nextTotal ← total + amount
          let j ← i + 1#usize
          ok (cont (seen.set (UScalar.cast .Usize n.name_type) true, nextTotal, j))
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.sni_list_valid_loop.body
  by_cases h : i.val < names.val.length
  · have hi : i < Slice.len names := by scalar_tac
    have hx : Slice.index_usize names i = ok names.val[i.val] := by
      have hs := Slice.index_usize_spec names i h
      cases he : Slice.index_usize names i <;> simp_all
    have hc : (UScalar.cast .Usize names.val[i.val].name_type).val =
        names.val[i.val].name_type.val := by scalar_tac
    have hb : (UScalar.cast .Usize names.val[i.val].name_type).val < seen.val.length := by
      have hp := seen.property
      have hk := Wire.val_lt names.val[i.val].name_type
      scalar_tac
    have hr : Array.index_usize seen (UScalar.cast .Usize names.val[i.val].name_type) =
        ok (bitmap seen names.val[i.val].name_type) := by
      have hs := Array.index_usize_spec seen (UScalar.cast .Usize names.val[i.val].name_type) hb
      cases he : Array.index_usize seen (UScalar.cast .Usize names.val[i.val].name_type) <;>
        simp_all [bitmap]
    simp only [h, hi, ↓reduceDIte, ↓reduceIte, hx, name_type_spec, payload_spec,
      lift, bind_ok, hr]
    split
    · rfl
    · by_cases ht : total.val > 65532
      · have ht' : total > 65532#usize := by scalar_tac
        simp only [ht, ht', ↓reduceIte]
      · have ht' : ¬ total > 65532#usize := by scalar_tac
        obtain ⟨room, he, hv⟩ : ∃ room, 65532#usize - total = ok room ∧
            room.val = 65532 - total.val := by
          have hs := Usize.sub_spec (x := 65532#usize) (y := total) (by scalar_tac)
          cases he : 65532#usize - total <;> simp_all
        simp only [ht, ht', ↓reduceIte, he, bind_ok]
        have hl : (Slice.len names.val[i.val].payload > room) =
            (names.val[i.val].payload.val.length > 65532 - total.val) := by
          apply propext
          scalar_tac
        simp only [hl]
        split
        · rfl
        · simp only [sni_payload_valid_spec, bind_ok, serverView]
          split
          · have hu : Array.update seen (UScalar.cast .Usize names.val[i.val].name_type) true =
                ok (seen.set (UScalar.cast .Usize names.val[i.val].name_type) true) := by
              have hs := Array.update_spec seen (UScalar.cast .Usize names.val[i.val].name_type) true hb
              cases he : Array.update seen (UScalar.cast .Usize names.val[i.val].name_type) true <;> simp_all
            simp only [hu, bind_ok]
          · rfl
  · have hi : ¬ i < Slice.len names := by scalar_tac
    simp only [h, hi, ↓reduceDIte, ↓reduceIte]

theorem sni_list_valid_loop_spec (names : Slice fictionet_proto_domain_names.ServerName)
    (seen : Array Bool 256#usize) (total i : Usize)
    (hi : i.val ≤ names.val.length) (ht : total.val ≤ 65535) :
    fictionet_proto_domain_names.sni_list_valid_loop serverInst names seen total i =
      ok (decide (DomainNameSniFacts.tailValid (bitmap seen) total.val
        ((serverNamesView names).drop i.val))) := by
  generalize hk : names.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing seen total i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.sni_list_valid_loop, loop]
    simp only []
    rw [sni_list_valid_loop_body_spec]
    by_cases h : i.val < names.val.length
    · simp only [h, ↓reduceDIte]
      have hd : (serverNamesView names).drop i.val = serverView names.val[i.val] ::
          (serverNamesView names).drop (i.val + 1) := by
        simp only [serverNamesView]
        rw [← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, List.map_drop]
      rw [hd, DomainNameSniFacts.tail_decision]
      simp only [serverView]
      split
      · simp only [bind_ok]
      · split
        · simp only [bind_ok]
        · rename_i htotal
          split
          · simp only [bind_ok]
          · rename_i hlength
            split
            · obtain ⟨amount, ha, hav⟩ : ∃ amount,
                  3#usize + Slice.len names.val[i.val].payload = ok amount ∧
                  amount.val = 3 + names.val[i.val].payload.val.length := by
                have hs := Usize.add_spec (x := 3#usize)
                  (y := Slice.len names.val[i.val].payload) (by scalar_tac)
                cases he : 3#usize + Slice.len names.val[i.val].payload <;> simp_all
              obtain ⟨nextTotal, hn, hnv⟩ : ∃ nextTotal, total + amount = ok nextTotal ∧
                  nextTotal.val = total.val + (3 + names.val[i.val].payload.val.length) := by
                have hs := Usize.add_spec (x := total) (y := amount) (by scalar_tac)
                cases he : total + amount <;> simp_all
              obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
                have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
                cases he : i + 1#usize <;> simp_all
              have hf := ih (names.val.length - j.val) (by omega)
                (seen.set (UScalar.cast .Usize names.val[i.val].name_type) true)
                nextTotal j (by omega) (by omega) rfl
              simp only [ha, hn, hj, bind_ok]
              rw [← fictionet_proto_domain_names.sni_list_valid_loop, hf]
              simp only [bitmap_set, hnv, hjv]
            · simp only [bind_ok]
    · have he : i.val = names.val.length := by omega
      have hd : (serverNamesView names).drop i.val = [] := by
        simp only [serverNamesView, ← List.map_drop, he, List.drop_length, List.map_nil]
      simp only [h, ↓reduceDIte, hd]
      simp [DomainNameSniFacts.tailValid, DomainNameSniFacts.size, ht]

theorem sni_list_valid_spec (names : Slice fictionet_proto_domain_names.ServerName) :
    fictionet_proto_domain_names.sni_list_valid serverInst names =
      ok (DomainNames.sniListValid (serverNamesView names)) := by
  rw [DomainNameSniFacts.list_valid]
  simp only [fictionet_proto_domain_names.sni_list_valid, core.slice.Slice.is_empty, bind_ok,
    serverNamesView, List.isEmpty_map, Slice.length]
  split
  · rename_i he
    have hn : names.val = [] := by
      simpa only [decide_eq_true_eq, List.length_eq_zero_iff] using he
    simp only [hn, List.map_nil, List.isEmpty_nil, Bool.not_true, Bool.false_and]
  · rename_i he
    have hn : names.val.isEmpty = false := by
      simp only [decide_eq_true_eq, List.length_eq_zero_iff] at he
      simpa only [List.isEmpty_eq_false_iff] using he
    have hm : bitmap (Array.repeat 256#usize false) = fun _ => false := by
      funext b
      simp only [bitmap, Array.repeat_val, List.getElem_replicate]
    have hs := sni_list_valid_loop_spec names (Array.repeat 256#usize false)
      0#usize 0#usize (by simp) (by scalar_tac)
    simpa only [serverNamesView, hn, show (0#usize).val = 0 from rfl, List.drop_zero, hm,
      Bool.not_false, Bool.true_and] using hs

#print axioms sni_list_valid_spec

end DomainNameSni
