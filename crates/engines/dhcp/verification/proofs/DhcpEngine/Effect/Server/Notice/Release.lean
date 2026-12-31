import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `notice::State::release`, the one place proofs read it

`release request interface`: silent unless option 54 names this server
(`named`) and the client has a row (`client_row`) whose address is
'ciaddr' (`receive::State::row`); then its place is unmarked (`unmark_live`),
the row's state becomes `Released` (through the bindings arena) and the
client's held offers go (`forget_offer`), RFC 2131 section 4.3.4.

Form: branching (four outcomes). `ReleaseRun` has one constructor per
outcome and `release_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpEffect.Server

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `release`, one constructor per outcome. -/
inductive ReleaseRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) :
    server.Outcome → server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  /-- Option 54 does not name this server: silent. -/
  | unnamed (named : server.notice.State.named inst s config r = ok false) :
      ReleaseRun inst s config r iface .Silent s
  /-- The client has no row: silent. -/
  | no_row (named : server.notice.State.named inst s config r = ok true)
      (row : server.notice.State.client_row inst s config r iface = ok none) :
      ReleaseRun inst s config r iface .Silent s
  /-- The client's row holds another address: silent. -/
  | other (named : server.notice.State.named inst s config r = ok true) (j : Usize)
      (row : server.notice.State.client_row inst s config r iface = ok (some j))
      (lease : server.Binding) (read : server.receive.State.row inst s j = ok lease)
      (differs : num lease.address ≠ r.header.ciaddr) :
      ReleaseRun inst s config r iface .Silent s
  /-- The client's row holds 'ciaddr': unmarked live, released, and its offers forgotten. -/
  | released (named : server.notice.State.named inst s config r = ok true) (j : Usize)
      (row : server.notice.State.client_row inst s config r iface = ok (some j))
      (lease : server.Binding) (read : server.receive.State.row inst s j = ok lease)
      (same : num lease.address = r.header.ciaddr)
      (s0 : server.State M B O D Pl J Po Va Pa Cl Cs Su)
      (unmarked : server.upkeep.State.unmark_live inst s config j = ok s0)
      (sb : Slice server.Binding) (back : Slice server.Binding → B)
      (view : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s0.bindings =
        ok (sb, back))
      (b : server.Binding) (put : server.Binding → Slice server.Binding)
      (at_ : Slice.index_mut_usize sb j = ok (b, put))
      (s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su)
      (forget : server.acknowledge.State.forget_offer inst
        { s0 with bindings := back (put { b with state := .Released }) } config
        lease.key = ok s1) :
      ReleaseRun inst s config r iface (.Released (DhcpAddress.addr r.header.ciaddr)) s1

theorem release_to_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (o : server.Outcome)
    (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (h : server.notice.State.release inst s config r iface = ok (o, s')) :
    ReleaseRun inst s config r iface o s' := by
  unfold server.notice.State.release at h
  simp only [DhcpAddress.to_bits_eq, DhcpAddress.from_bits_eq, bind_ok] at h
  obtain ⟨nb, hnb, h⟩ := bind_ok_iff.1 h
  cases nb
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .unnamed hnb
  simp only [↓reduceIte] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_iff.1 h
  cases row with
  | none =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .no_row hnb hrow
  | some j =>
    simp only at h
    obtain ⟨lease, hl, h⟩ := bind_ok_iff.1 h
    by_cases ha : num lease.address = r.header.ciaddr
    swap
    · have hne : (num lease.address != r.header.ciaddr) = true := by simpa using ha
      simp only [hne, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .other hnb j hrow lease hl ha
    have hne : (num lease.address != r.header.ciaddr) = false := by simpa using ha
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s0, hs0, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨sb, back⟩, hmut, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨b, put⟩, hidx, h⟩ := bind_ok_iff.1 h
    obtain ⟨s1, hf, h⟩ := bind_ok_iff.1 h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .released hnb j hrow lease hl ha s0 hs0 sb back hmut b put hidx s1 hf

theorem release_of_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (o : server.Outcome)
    (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (hr : ReleaseRun inst s config r iface o s')
        :
    server.notice.State.release inst s config r iface = ok (o, s') := by
  unfold server.notice.State.release
  simp only [DhcpAddress.to_bits_eq, DhcpAddress.from_bits_eq, bind_ok]
  cases hr with
  | unnamed hn => simp only [hn, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | no_row hn hrow => simp only [hn, bind_ok, ↓reduceIte, hrow]
  | other hn j hrow lease hl ha =>
    have hne : (num lease.address != r.header.ciaddr) = true := by simpa using ha
    simp only [hn, bind_ok, ↓reduceIte, hrow, hl, hne]
  | released hn j hrow lease hl ha s0 hs0 sb back hmut b put hidx s1 hf =>
    have hne : (num lease.address != r.header.ciaddr) = false := by simpa using ha
    simp only [hn, bind_ok, ↓reduceIte, hrow, hl, hne, Bool.false_eq_true, hs0]
    rw [hmut, DhcpServerDraft.bind_ok₂, hidx, DhcpServerDraft.bind_ok₂]
    simp only [hf, bind_ok]

/-- The effect lemma of `notice::State::release`. -/
theorem release_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (o : server.Outcome)
    (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.notice.State.release inst s config r iface = ok (o, s') ↔ ReleaseRun inst s config r
        iface o s' :=
  ⟨release_to_run inst s config r iface o s', release_of_run inst s config r iface o s'⟩

end DhcpEffect.Server
