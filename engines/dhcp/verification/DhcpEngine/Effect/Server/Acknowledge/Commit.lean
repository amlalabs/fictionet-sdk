import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `acknowledge::Server::commit`, the one place proofs read it

`commit slot binding`: `binding` is written into row `slot` of the
bindings arena; when `slot` is the first unused row, the count of rows in
use grows by one.

Form: branching (two outcomes). `CommitRun` has one constructor per outcome
and `commit_effect` is the iff. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D J : Type}

/-- A run of `commit`, one constructor per outcome. -/
inductive CommitRun (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (slot : Usize) (nb : server.Binding) : server.Server M B O D J → Prop
  /-- `slot` is the first unused row: written, and one more row in use. -/
  | grow {sb : Slice server.Binding} {back : Slice server.Binding → B} {x : server.Binding}
      {put : server.Binding → Slice server.Binding} {n : Usize}
      (view : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s.arenas.bindings =
        ok (sb, back))
      (at_ : Slice.index_mut_usize sb slot = ok (x, put))
      (last : slot = s.bindings_len)
      (count : s.bindings_len + 1#usize = ok n) :
      CommitRun inst s slot nb
        { s with bindings_len := n, arenas := { s.arenas with bindings := back (put nb) } }
  /-- `slot` is a row in use: written. -/
  | overwrite {sb : Slice server.Binding} {back : Slice server.Binding → B} {x : server.Binding}
      {put : server.Binding → Slice server.Binding}
      (view : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s.arenas.bindings =
        ok (sb, back))
      (at_ : Slice.index_mut_usize sb slot = ok (x, put))
      (inUse : slot ≠ s.bindings_len) :
      CommitRun inst s slot nb { s with arenas := { s.arenas with bindings := back (put nb) } }

/-- The effect lemma of `acknowledge::Server::commit`. -/
theorem commit_effect (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (slot : Usize) (nb : server.Binding) (s' : server.Server M B O D J) :
    server.acknowledge.Server.commit inst s slot nb = ok s' ↔ CommitRun inst s slot nb s' := by
  unfold server.acknowledge.Server.commit
  constructor
  · intro h
    obtain ⟨⟨sb, back⟩, hv, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨x, put⟩, hi, h⟩ := bind_ok_iff.1 h
    simp only [uncurry_apply_pair] at h
    by_cases he : slot = s.bindings_len
    · rw [ite_eq_left he] at h
      obtain ⟨n, hn, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      exact .grow hv hi he hn
    · rw [ite_eq_right he] at h
      cases ok_inj h
      exact .overwrite hv hi he
  · intro hr
    cases hr with
    | grow hv hi he hn =>
      rw [hv, DhcpServerDraft.bind_ok₂, hi, DhcpServerDraft.bind_ok₂, ite_eq_left he, hn, bind_ok]
    | overwrite hv hi he =>
      rw [hv, DhcpServerDraft.bind_ok₂, hi, DhcpServerDraft.bind_ok₂, ite_eq_right he]

end DhcpServerAck
