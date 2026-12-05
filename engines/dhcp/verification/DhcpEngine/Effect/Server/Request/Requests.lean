import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Record.Server.View
import DhcpArea

/-! # `request::Request::requests`, the one place proofs read it

`Request::requests request joined code`: whether the parameter request
list (`Octets::value` of 'prl') holds `code`.

Form: straight-line (one outcome). `requests_eq` is its equation lemma,
through `requests_loop_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

open DhcpServerView

private theorem oct_inj {a b : U8} : oct a = oct b ↔ a = b := by
  constructor
  · intro h
    have e := congrArg UInt8.toNat h
    exact UScalar.eq_of_val_eq e
  · rintro rfl
    rfl

private theorem requests_loop_eq (code : U8) (list : Slice U8) :
    ∀ k (i : Usize), list.val.length - i.val = k → i.val ≤ list.val.length →
      server.request.Request.requests_loop code list i =
        ok (((list.val.drop i.val).map oct).contains (oct code)) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have hi' : i.val = list.val.length := by omega
    rw [server.request.Request.requests_loop]
    have hc : ¬ i < Slice.len list := by scalar_tac
    simp [hc, hi']
  | succ k ih =>
    intro i hk hi
    have hlt : i.val < list.val.length := by omega
    rw [server.request.Request.requests_loop]
    have hc : i < Slice.len list := by scalar_tac
    simp only [hc, ↓reduceIte, DhcpArea.idx list i hlt, bind_ok]
    split
    · next he =>
      rw [List.drop_eq_getElem_cons hlt]
      simp [he]
    · next he =>
      obtain ⟨i3, hi3, hi3v⟩ := DhcpServerEffect.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
      rw [hi3, bind_ok, ih i3 (by omega) (by omega), hi3v']
      have key : oct code ∈ (list.val.drop (i.val + 1)).map oct ↔
          oct code ∈ (list.val.drop i.val).map oct := by
        rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd (oct_inj.mp h).symm he
          · exact h
      congr 1
      exact Bool.eq_iff_iff.mpr (by simpa using key)

/-- The effect lemma of `Request::requests`: whether the octets of 'prl'
hold `code`. -/
theorem requests_eq (r : server.request.Request) (j : Slice U8) (code : U8) {s : Slice U8}
    (hs : server.request.Octets.value r.prl j = ok s) :
    server.request.Request.requests r j code = ok ((s.val.map oct).contains (oct code)) := by
  unfold server.request.Request.requests
  rw [hs, bind_ok, requests_loop_eq code s _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

end DhcpServerReq
