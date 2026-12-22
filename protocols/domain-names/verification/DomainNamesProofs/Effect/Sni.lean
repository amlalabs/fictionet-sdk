module

public import DomainNamesProofs.Effect.Quad
import all FictionetProtoDomainNames.Groups.ServerName_Insts_Fictionet_proto_domain_namesServerNameView_name_type
import all FictionetProtoDomainNames.Groups.ServerName_Insts_Fictionet_proto_domain_namesServerNameView_payload
import all FictionetProtoDomainNames.Groups.sni_list_valid_loop_body
import all FictionetProtoDomainNames.Groups.sni_payload_valid

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNamesProofs.Effect

set_option backward.isDefEq.respectTransparency false

local notation "serverInst" =>
  fictionet_proto_domain_names.ServerName.Insts.Fictionet_proto_domain_namesServerNameView

/-! ## SNI payload and server-name list -/

def sniEntryValid (kind : U8) (payload : List U8) : Bool :=
  kind.val != 0 || isSniHostName payload

def sniBitmap (seen : Array Bool 256#usize) (b : U8) : Bool :=
  seen.val[b.val]'(by have hp := seen.property; have hb := Wire.val_lt b; scalar_tac)

def markKind (seen : U8 → Bool) (kind : U8) : U8 → Bool :=
  fun b => if b = kind then true else seen b

def sniTailLoop (seen : U8 → Bool) (total : Nat) : List (U8 × List U8) → Bool
  | [] => true
  | (kind, payload) :: rest =>
    if seen kind then false
    else if total > 65532 then false
    else if payload.length > 65532 - total then false
    else if sniEntryValid kind payload then
      sniTailLoop (markKind seen kind) (total + (3 + payload.length)) rest
    else false

def sniListEval (ns : List (U8 × List U8)) : Bool :=
  !ns.isEmpty && sniTailLoop (fun _ => false) 0 ns

def serverPairs (ns : Slice fictionet_proto_domain_names.ServerName) : List (U8 × List U8) :=
  ns.val.map (fun n => (n.name_type, n.payload.val))

theorem sniBitmap_set (seen : Array Bool 256#usize) (kind : U8) :
    sniBitmap (seen.set (UScalar.cast .Usize kind) true) = markKind (sniBitmap seen) kind := by
  have hcast : (UScalar.cast .Usize kind).val = kind.val := by scalar_tac
  funext b
  simp only [sniBitmap, Array.set_val_eq, markKind, hcast]
  by_cases hb : b = kind
  · subst b; simp
  · have hv : b.val ≠ kind.val := fun he => hb (UScalar.eq_of_val_eq he)
    simp only [List.getElem_set_ne (Ne.symm hv), hb, ↓reduceIte]

theorem server_name_type_effect (n : fictionet_proto_domain_names.ServerName) :
    fictionet_proto_domain_names.ServerName.Insts.Fictionet_proto_domain_namesServerNameView.name_type n =
      ok n.name_type := by rfl

theorem server_payload_effect (n : fictionet_proto_domain_names.ServerName) :
    fictionet_proto_domain_names.ServerName.Insts.Fictionet_proto_domain_namesServerNameView.payload n =
      ok n.payload := by rfl

theorem sni_payload_valid_effect (kind : U8) (payload : Slice U8) :
    fictionet_proto_domain_names.sni_payload_valid kind payload =
      ok (sniEntryValid kind payload.val) := by
  unfold fictionet_proto_domain_names.sni_payload_valid sniEntryValid
  by_cases hk : kind = 0#u8
  · subst kind
    simpa using sni_host_name_effect payload
  · have hv : kind.val ≠ 0 := by scalar_tac
    simp [hk, hv]

theorem sni_list_valid_loop_body_effect (names : Slice fictionet_proto_domain_names.ServerName)
    (seen : Array Bool 256#usize) (total i : Usize) :
    fictionet_proto_domain_names.sni_list_valid_loop.body serverInst names seen total i =
      if h : i.val < names.val.length then
        let n := names.val[i.val]
        if sniBitmap seen n.name_type then ok (done false)
        else if total.val > 65532 then ok (done false)
        else if n.payload.val.length > 65532 - total.val then ok (done false)
        else if sniEntryValid n.name_type n.payload.val then do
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
        ok (sniBitmap seen names.val[i.val].name_type) := by
      have hs := Array.index_usize_spec seen (UScalar.cast .Usize names.val[i.val].name_type) hb
      cases he : Array.index_usize seen (UScalar.cast .Usize names.val[i.val].name_type) <;>
        simp_all [sniBitmap]
    simp only [h, hi, ↓reduceDIte, ↓reduceIte, hx, server_name_type_effect, server_payload_effect,
      lift, bind_ok, hr]
    split
    · rfl
    · by_cases ht : total.val > 65532
      · have ht' : total > 65532#usize := by scalar_tac
        simp only [ht, ht', ↓reduceIte]
      · have ht' : ¬ total > 65532#usize := by scalar_tac
        obtain ⟨room, he, hv⟩ := sub_ok 65532#usize total (by scalar_tac)
        simp only [ht, ht', ↓reduceIte, he, bind_ok]
        have hl : (Slice.len names.val[i.val].payload > room) =
            (names.val[i.val].payload.val.length > 65532 - total.val) := by
          apply propext; scalar_tac
        simp only [hl]
        split
        · rfl
        · simp only [sni_payload_valid_effect, bind_ok]
          split
          · have hu : Array.update seen (UScalar.cast .Usize names.val[i.val].name_type) true =
                ok (seen.set (UScalar.cast .Usize names.val[i.val].name_type) true) := by
              have hs := Array.update_spec seen (UScalar.cast .Usize names.val[i.val].name_type) true hb
              cases he : Array.update seen (UScalar.cast .Usize names.val[i.val].name_type) true <;> simp_all
            simp only [hu, bind_ok]
          · rfl
  · have hi : ¬ i < Slice.len names := by scalar_tac
    simp only [h, hi, ↓reduceDIte, ↓reduceIte]

theorem sni_list_valid_loop_effect (names : Slice fictionet_proto_domain_names.ServerName)
    (seen : Array Bool 256#usize) (total i : Usize)
    (hi : i.val ≤ names.val.length) (ht : total.val ≤ 65535) :
    fictionet_proto_domain_names.sni_list_valid_loop serverInst names seen total i =
      ok (sniTailLoop (sniBitmap seen) total.val ((serverPairs names).drop i.val)) := by
  generalize hk : names.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing seen total i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.sni_list_valid_loop, loop]
    simp only []
    rw [sni_list_valid_loop_body_effect]
    by_cases h : i.val < names.val.length
    · simp only [h, ↓reduceDIte]
      have hd : (serverPairs names).drop i.val =
          (names.val[i.val].name_type, names.val[i.val].payload.val) ::
            (serverPairs names).drop (i.val + 1) := by
        simp only [serverPairs]
        rw [← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, List.map_drop]
      rw [hd, sniTailLoop]
      split
      · simp only [bind_ok]
      · split
        · simp only [bind_ok]
        · rename_i htotal
          split
          · simp only [bind_ok]
          · rename_i hlength
            split
            · obtain ⟨amount, ha, hav⟩ := add_ok 3#usize (Slice.len names.val[i.val].payload) (by scalar_tac)
              have hav' : amount.val = 3 + names.val[i.val].payload.val.length := by
                simpa [Slice.len_val] using hav
              obtain ⟨nextTotal, hn, hnv⟩ := add_ok total amount (by scalar_tac)
              obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
              have hf := ih (names.val.length - j.val) (by omega)
                (seen.set (UScalar.cast .Usize names.val[i.val].name_type) true)
                nextTotal j (by omega) (by omega) rfl
              simp only [ha, hn, hj, bind_ok]
              rw [← fictionet_proto_domain_names.sni_list_valid_loop, hf]
              simp only [sniBitmap_set, hnv, hav', hjv]
            · simp only [bind_ok]
    · have he : i.val = names.val.length := by omega
      have hd : (serverPairs names).drop i.val = [] := by
        simp only [serverPairs, ← List.map_drop, he, List.drop_length, List.map_nil]
      simp only [h, ↓reduceDIte, hd, sniTailLoop, bind_ok]

theorem sni_list_valid_effect (names : Slice fictionet_proto_domain_names.ServerName) :
    fictionet_proto_domain_names.sni_list_valid serverInst names =
      ok (sniListEval (serverPairs names)) := by
  simp only [fictionet_proto_domain_names.sni_list_valid, core.slice.Slice.is_empty, bind_ok,
    sniListEval, serverPairs, List.isEmpty_map, Slice.length]
  split
  · rename_i he
    have hn : names.val = [] := by
      simpa only [decide_eq_true_eq, List.length_eq_zero_iff] using he
    simp only [hn, List.map_nil, List.isEmpty_nil, Bool.not_true, Bool.false_and]
  · rename_i he
    have hn : names.val.isEmpty = false := by
      simp only [decide_eq_true_eq, List.length_eq_zero_iff] at he
      simpa only [List.isEmpty_eq_false_iff] using he
    have hm : sniBitmap (Array.repeat 256#usize false) = fun _ => false := by
      funext b
      simp only [sniBitmap, Array.repeat_val, List.getElem_replicate]
    have hs := sni_list_valid_loop_effect names (Array.repeat 256#usize false)
      0#usize 0#usize (by simp) (by scalar_tac)
    simpa only [serverPairs, hn, show (0#usize).val = 0 from rfl, List.drop_zero, hm,
      Bool.not_false, Bool.true_and] using hs

end DomainNamesProofs.Effect
