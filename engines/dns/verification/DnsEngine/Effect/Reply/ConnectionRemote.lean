import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `reply::connection_remote`, the one place proofs read it

`connection_remote` is the remote end of connection `key` among the first
`count` connections: the last of them with that key, or none.
`connection_remote_eq` states it as the closed form `connectionRemoteOf`;
it is the only proof that unfolds `reply.connection_remote` or names its
loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {C : Usize}

/-- The remote end of the last of the first `count` connections with key
`key`, if any has it. -/
def connectionRemoteOf (conns : Array Connection C) (count : Usize) (key : U64) :
    Option Endpoint :=
  (((conns.val.take count.val).filter (fun c => decide (c.key = key))).getLast?).map
    (fun c => c.remote)

/-- The window of connections the loop has still to visit from `pos`. -/
private def connectionRemoteRest (conns : Array Connection C) (count pos : Usize) :
    List Connection :=
  (conns.val.take count.val).drop pos.val

private theorem connection_remote_last (c : Connection) (l : List Connection)
    (found : Option Endpoint) :
    (((c :: l).getLast?).map (fun c => c.remote)).or found =
      ((l.getLast?).map (fun c => c.remote)).or (some c.remote) := by
  rw [List.getLast?_cons]
  cases l.getLast? <;> rfl

private theorem connection_remote_loop_eq (conns : Array Connection C) (count : Usize)
    (key : U64) :
    ∀ (n : Nat) (found : Option Endpoint) (pos : Usize), count.val - pos.val = n →
      reply.connection_remote_loop conns count key found pos =
        ok ((((connectionRemoteRest conns count pos).filter
          (fun c => decide (c.key = key))).getLast?.map (fun c => c.remote)).or found) := by
  have hlen : conns.val.length = C.val := conns.property
  intro n
  induction n with
  | zero =>
    intro found pos hn
    have hge : ¬ pos < count := by scalar_tac
    have hnil : connectionRemoteRest conns count pos = [] := by
      unfold connectionRemoteRest
      apply List.drop_eq_nil_of_le
      simp only [List.length_take]
      scalar_tac
    unfold reply.connection_remote_loop
    simp [hge, hnil]
  | succ n ih =>
    intro found pos hn
    have hlt : pos < count := by scalar_tac
    obtain ⟨pos1, next, hv⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 1#usize)
      (by scalar_tac))
    have hv' : pos1.val = pos.val + 1 := by simpa using hv
    by_cases hC : pos < C
    · have hl : pos.val < conns.val.length := by rw [hlen]; scalar_tac
      have hidx : Array.index_usize conns pos = ok (conns.val[pos.val]'hl) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hl]
      have htl : pos.val < (conns.val.take count.val).length := by
        simp only [List.length_take]; scalar_tac
      have hrest : connectionRemoteRest conns count pos =
          conns.val[pos.val]'hl :: connectionRemoteRest conns count pos1 := by
        unfold connectionRemoteRest
        rw [List.drop_eq_getElem_cons htl, hv', List.getElem_take]
      rw [hrest]
      by_cases hkey : (conns.val[pos.val]'hl).key = key
      · unfold reply.connection_remote_loop
        simp only [hlt, hC, ↓reduceIte, hidx, hkey, bind_ok, bind_tc_ok, next,
          ih _ pos1 (by scalar_tac)]
        simp only [List.filter_cons, hkey, decide_true, ↓reduceIte]
        rw [connection_remote_last]
      · unfold reply.connection_remote_loop
        simp only [hlt, hC, ↓reduceIte, hidx, hkey, bind_ok, bind_tc_ok, next,
          ih _ pos1 (by scalar_tac)]
        simp [List.filter_cons, hkey]
    · have hnil : ∀ q : Usize, pos.val ≤ q.val → connectionRemoteRest conns count q = [] := by
        intro q hq
        unfold connectionRemoteRest
        apply List.drop_eq_nil_of_le
        simp only [List.length_take]
        scalar_tac
      unfold reply.connection_remote_loop
      simp only [hlt, hC, ↓reduceIte, bind_ok, bind_tc_ok, next, ih _ pos1 (by scalar_tac),
        hnil pos1 (by scalar_tac), hnil pos (le_refl _)]

/-- The effect lemma of `reply::connection_remote`. -/
theorem connection_remote_eq (conns : Array Connection C) (count : Usize) (key : U64) :
    reply.connection_remote conns count key = ok (connectionRemoteOf conns count key) := by
  unfold reply.connection_remote
  rw [connection_remote_loop_eq conns count key _ none 0#usize rfl]
  simp [connectionRemoteRest, connectionRemoteOf]

/-- A remote end found is that of one of the first `count` connections with
key `key`. -/
theorem connectionRemoteOf_some (conns : Array Connection C) (count : Usize) (key : U64)
    (e : Endpoint) (h : connectionRemoteOf conns count key = some e) :
    ∃ c ∈ conns.val.take count.val, c.key = key ∧ c.remote = e := by
  unfold connectionRemoteOf at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_getLast? hc
  rw [List.mem_filter] at hmem
  exact ⟨c, hmem.1, by simpa using hmem.2, rfl⟩

/-- None is found exactly when none of the first `count` connections has key
`key`. -/
theorem connectionRemoteOf_none (conns : Array Connection C) (count : Usize) (key : U64) :
    connectionRemoteOf conns count key = none ↔ ∀ c ∈ conns.val.take count.val, c.key ≠ key := by
  unfold connectionRemoteOf
  simp [List.filter_eq_nil_iff]

/-! ## res-log -/

/-- `connection_remote` reads only the keys and the remote ends of the
connections. -/
theorem connectionRemoteOf_congr {conns conns' : Array Connection C} (count : Usize) (key : U64)
    (h : conns'.val.map (fun c => (c.key, c.remote)) = conns.val.map (fun c => (c.key, c.remote))) :
    connectionRemoteOf conns' count key = connectionRemoteOf conns count key := by
  have e : ∀ cs : Array Connection C, connectionRemoteOf cs count key =
      ((((cs.val.map (fun c => (c.key, c.remote))).take count.val).filter
        (fun e => decide (e.1 = key))).getLast?).map Prod.snd := by
    intro cs
    unfold connectionRemoteOf
    rw [← List.map_take, List.filter_map, List.getLast?_map, Option.map_map]
    rfl
  rw [e, e, h]

end DnsEffect.Reply
