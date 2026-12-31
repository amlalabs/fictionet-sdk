import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `notice::State::decline`, the one place proofs read it

`decline request interface`: silent unless option 54 names this server
(`named`), the request carries a valid address (`Address::valid`) and the
client holds it (`owns`); refused when there is no room to record it
(`room_to_decline`) or the declined table is full (`mark_declined`); else
the address is marked declined at the server's second (`now_s`), marked
declined in the places arena, and, when the client's row (`client_row`,
`receive::State::row`) holds it, unmarked live and released (RFC 2131
section 4.3.3).

Form: branching (eight outcomes). `DeclineRun` has one constructor per
outcome and `decline_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpEffect.Server

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `decline`, one constructor per outcome. -/
inductive DeclineRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) :
    server.Outcome → server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  /-- Option 54 does not name this server: silent. -/
  | unnamed (named : server.notice.State.named inst s config r = ok false) :
      DeclineRun inst s config r iface .Silent s
  /-- No valid requested address: silent. -/
  | no_address (named : server.notice.State.named inst s config r = ok true)
      (valid : server.request.Address.valid r.requested = ok none) :
      DeclineRun inst s config r iface .Silent s
  /-- The client does not hold the address: silent. -/
  | not_owned {a : U32} (named : server.notice.State.named inst s config r = ok true)
      (valid : server.request.Address.valid r.requested = ok (some a))
      (owns : server.notice.State.owns inst s config r iface a = ok false) :
      DeclineRun inst s config r iface .Silent s
  /-- No room to record the decline: refused. -/
  | no_room {a : U32} (named : server.notice.State.named inst s config r = ok true)
      (valid : server.request.Address.valid r.requested = ok (some a))
      (owns : server.notice.State.owns inst s config r iface a = ok true)
      (room : server.notice.State.room_to_decline inst s config a = ok false) :
      DeclineRun inst s config r iface .Refused s
  /-- The declined table is full: refused, the rows `mark_declined` wrote
  kept. -/
  | full {a : U32} {row : Option Usize} {ns : U64} {sd s1 : Slice server.Declined}
      {back : Slice server.Declined → D}
      (named : server.notice.State.named inst s config r = ok true)
      (valid : server.request.Address.valid r.requested = ok (some a))
      (owns : server.notice.State.owns inst s config r iface a = ok true)
      (room : server.notice.State.room_to_decline inst s config a = ok true)
      (clientRow : server.notice.State.client_row inst s config r iface = ok row)
      (now : server.receive.State.now_s inst s = ok ns)
      (view : inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst.as_mut s.declined =
        ok (sd, back))
      (mark : server.table.mark_declined sd s.declined_len a ns = ok (none, s1)) :
      DeclineRun inst s config r iface .Refused
        { s with declined := back s1 }
  /-- Marked; the client has no row. -/
  | no_row {a : U32} {ns : U64} {sd s1 : Slice server.Declined}
      {back : Slice server.Declined → D} {n : Usize}
          {st1 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      (named : server.notice.State.named inst s config r = ok true)
      (valid : server.request.Address.valid r.requested = ok (some a))
      (owns : server.notice.State.owns inst s config r iface a = ok true)
      (room : server.notice.State.room_to_decline inst s config a = ok true)
      (clientRow : server.notice.State.client_row inst s config r iface = ok none)
      (now : server.receive.State.now_s inst s = ok ns)
      (view : inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst.as_mut s.declined =
        ok (sd, back))
      (mark : server.table.mark_declined sd s.declined_len a ns = ok (some n, s1))
      (marked_place : server.upkeep.State.mark inst
        { s with declined_len := n, declined := back s1 } config
        a .Declined = ok st1) :
      DeclineRun inst s config r iface (.Declined (DhcpAddress.addr a)) st1
  /-- Marked; the client's row holds another address and stays. -/
  | other {a : U32} {j : Usize} {ns : U64} {sd s1 : Slice server.Declined}
      {back : Slice server.Declined → D} {n : Usize}
          {st1 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {lease : server.Binding}
      (named : server.notice.State.named inst s config r = ok true)
      (valid : server.request.Address.valid r.requested = ok (some a))
      (owns : server.notice.State.owns inst s config r iface a = ok true)
      (room : server.notice.State.room_to_decline inst s config a = ok true)
      (clientRow : server.notice.State.client_row inst s config r iface = ok (some j))
      (now : server.receive.State.now_s inst s = ok ns)
      (view : inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst.as_mut s.declined =
        ok (sd, back))
      (mark : server.table.mark_declined sd s.declined_len a ns = ok (some n, s1))
      (marked_place : server.upkeep.State.mark inst
        { s with declined_len := n, declined := back s1 } config
        a .Declined = ok st1)
      (read : server.receive.State.row inst st1 j = ok lease)
      (differs : num lease.address ≠ a) :
      DeclineRun inst s config r iface (.Declined (DhcpAddress.addr a)) st1
  /-- Marked; the client's row holds the address, is unmarked live and released. -/
  | released {a : U32} {j : Usize} {ns : U64} {sd s1 : Slice server.Declined}
      {back : Slice server.Declined → D} {n : Usize}
      {st1 st2 : server.State M B O D Pl J Po Va Pa Cl Cs Su} {lease : server.Binding}
      {sb : Slice server.Binding} {backB : Slice server.Binding → B} {b : server.Binding}
      {put : server.Binding → Slice server.Binding}
      (named : server.notice.State.named inst s config r = ok true)
      (valid : server.request.Address.valid r.requested = ok (some a))
      (owns : server.notice.State.owns inst s config r iface a = ok true)
      (room : server.notice.State.room_to_decline inst s config a = ok true)
      (clientRow : server.notice.State.client_row inst s config r iface = ok (some j))
      (now : server.receive.State.now_s inst s = ok ns)
      (view : inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst.as_mut s.declined =
        ok (sd, back))
      (mark : server.table.mark_declined sd s.declined_len a ns = ok (some n, s1))
      (marked_place : server.upkeep.State.mark inst
        { s with declined_len := n, declined := back s1 } config
        a .Declined = ok st1)
      (read : server.receive.State.row inst st1 j = ok lease)
      (same : num lease.address = a)
      (unmarked_live : server.upkeep.State.unmark_live inst st1 config j = ok st2)
      (bindings : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut st2.bindings =
        ok (sb, backB))
      (at_ : Slice.index_mut_usize sb j = ok (b, put)) :
      DeclineRun inst s config r iface (.Declined (DhcpAddress.addr a))
        { st2 with bindings := backB (put { b with state := .Released }) }

theorem decline_to_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (o : server.Outcome)
    (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (h : server.notice.State.decline inst s config r iface = ok (o, s')) :
    DeclineRun inst s config r iface o s' := by
  unfold server.notice.State.decline at h
  simp only [DhcpAddress.to_bits_eq, DhcpAddress.from_bits_eq, bind_ok] at h
  obtain ⟨nb, hnb, h⟩ := bind_ok_iff.1 h
  cases nb
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .unnamed hnb
  simp only [↓reduceIte] at h
  obtain ⟨va, hva, h⟩ := bind_ok_iff.1 h
  cases va with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .no_address hnb hva
  | some a =>
  simp only at h
  obtain ⟨ob, hob, h⟩ := bind_ok_iff.1 h
  cases ob
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .not_owned hnb hva hob
  simp only [↓reduceIte] at h
  obtain ⟨rb, hrb, h⟩ := bind_ok_iff.1 h
  cases rb
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .no_room hnb hva hob hrb
  simp only [↓reduceIte] at h
  obtain ⟨row, hrow, h⟩ := bind_ok_iff.1 h
  obtain ⟨ns, hns, h⟩ := bind_ok_iff.1 h
  obtain ⟨⟨sd, back⟩, hsd, h⟩ := bind_ok_iff.1 h
  obtain ⟨⟨o1, s1⟩, hmark, h⟩ := bind_ok_iff.1 h
  cases o1 with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .full hnb hva hob hrb hrow hns hsd hmark
  | some n =>
  obtain ⟨st1, hmp, h⟩ := bind_ok_iff.1 h
  cases row with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .no_row hnb hva hob hrb hrow hns hsd hmark hmp
  | some j =>
  obtain ⟨lease, hl, h⟩ := bind_ok_iff.1 h
  by_cases ha : num lease.address = a
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨st2, hul, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨sb, backB⟩, hsb, h⟩ := bind_ok_iff.1 h
    obtain ⟨⟨b, put⟩, hidx, h⟩ := bind_ok_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .released hnb hva hob hrb hrow hns hsd hmark hmp hl ha hul hsb hidx
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .other hnb hva hob hrb hrow hns hsd hmark hmp hl ha

theorem decline_of_run (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (o : server.Outcome)
    (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (hr : DeclineRun inst s config r iface o s')
        :
    server.notice.State.decline inst s config r iface = ok (o, s') := by
  unfold server.notice.State.decline
  simp only [DhcpAddress.to_bits_eq, DhcpAddress.from_bits_eq, bind_ok]
  cases hr with
  | unnamed hn => simp only [hn, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | no_address hn hv => simp only [hn, bind_ok, ↓reduceIte, hv]
  | not_owned hn hv ho => simp only [hn, bind_ok, ↓reduceIte, hv, ho, Bool.false_eq_true]
  | no_room hn hv ho hr => simp only [hn, bind_ok, ↓reduceIte, hv, ho, hr, Bool.false_eq_true]
  | full hn hv ho hr hrow hns hsd hm =>
    simp only [hn, bind_ok, ↓reduceIte, hv, ho, hr, hrow, hns]
    rw [hsd, DhcpServerDraft.bind_ok₂, hm, DhcpServerDraft.bind_ok₂]
  | no_row hn hv ho hr hrow hns hsd hm hmp =>
    simp only [hn, bind_ok, ↓reduceIte, hv, ho, hr, hrow, hns]
    rw [hsd, DhcpServerDraft.bind_ok₂, hm, DhcpServerDraft.bind_ok₂]
    simp only [hmp, bind_ok]
  | other hn hv ho hr hrow hns hsd hm hmp hl ha =>
    simp only [hn, bind_ok, ↓reduceIte, hv, ho, hr, hrow, hns]
    rw [hsd, DhcpServerDraft.bind_ok₂, hm, DhcpServerDraft.bind_ok₂]
    simp only [hmp, bind_ok, hl, ha, ↓reduceIte]
  | released hn hv ho hr hrow hns hsd hm hmp hl ha hul hsb hidx =>
    simp only [hn, bind_ok, ↓reduceIte, hv, ho, hr, hrow, hns]
    rw [hsd, DhcpServerDraft.bind_ok₂, hm, DhcpServerDraft.bind_ok₂]
    simp only [hmp, bind_ok, hl, ha, ↓reduceIte, hul]
    rw [hsb, DhcpServerDraft.bind_ok₂, hidx, DhcpServerDraft.bind_ok₂]

/-- The effect lemma of `notice::State::decline`. -/
theorem decline_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface : U32) (o : server.Outcome)
    (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.notice.State.decline inst s config r iface = ok (o, s') ↔ DeclineRun inst s config r
        iface o s' :=
  ⟨decline_to_run inst s config r iface o s', decline_of_run inst s config r iface o s'⟩

end DhcpEffect.Server
