import FictionetLayerTcp
import StorageLaws
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.RowsInvPlus.Host.FlushReset
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Seat.Swap
import TcpLayer.Effect.Tcp.Unseat
import TcpLayer.Lemmas.Cookie.Tag

/-! # `Tcp::unseat` keeps the invariant

`unseat_keeps`: taking a row out of its place keeps `TcpTopInvPlus`, with what
crossed unchanged. `unseat` takes out only a CLOSED row with no report
pending; a reset that row owes goes to the host's ring first, which the log
records as the RFC's flush of an owed ABORT reset (`flushAbort`, at the log's
latest time). Every other case leaves the host as it was.

* `take_keeps`: `Places::take` of a CLOSED row that owes no reset and has no
  report pending, whatever `prepared` becomes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerSeat

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem take_keeps {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {o : Option (conn.Conn Bf Rn)} {t : Rw} (p : Prepared)
    (places : Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (clean : ClosedClean row)
    (ht : mem.fictionet_corelayerPlacesSelf_RowsConnInst.take s.rows at_ = ok (o, t)) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with rows := t, prepared := p } l h := by
  cases o with
  | none =>
    obtain rfl := places.2.2.2 s.rows at_ t ht
    exact swap_keeps s.rows p H rfl (fun _ _ hx => Or.inl hx) (fun _ _ hx => Or.inl hx)
  | some x =>
    obtain ⟨-, count, rows⟩ := places.2.2.1 s.rows at_ x t ht
    exact swap_keeps t p H count
      (fun j y hy => by
        rw [rows j] at hy
        by_cases hj : j = at_
        · simp only [hj, ↓reduceIte] at hy; cases ok_inj hy
        · simp only [hj, ↓reduceIte] at hy; exact Or.inl hy)
      (fun j y hy => by
        by_cases hj : j = at_
        · subst hj
          rw [hrow] at hy
          obtain rfl := Option.some.inj (ok_inj hy)
          exact Or.inr clean
        · exact Or.inl (by rw [rows j]; simp only [hj, ↓reduceIte]; exact hy))

theorem unseat_keeps {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {o : Option (conn.Conn Bf Rn)}
    (places : Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (run : Tcp.unseat mem s at_ = ok (o, s')) :
    ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have unchanged : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu s (l ++ es) h ∧ r.At (r.latest l) es ∧
        OnTime r l es (r.latest l) (r.latest l) := fun H' =>
    ⟨[], (by rw [List.append_nil]; exact H'), (fun _ he => nomatch he),
      (fun hrec => by rw [List.append_nil]; exact hrec)⟩
  simp only [TcpEffect.Tcp.unseat_eq] at run
  obtain ⟨o0, ho0, run⟩ := bind_ok_inv run
  cases o0 with
  | none =>
    obtain rfl := (Prod.mk.inj (ok_inj run)).2
    exact unchanged H
  | some row =>
    obtain ⟨b, hb, run⟩ := bind_ok_inv run
    have hclosed : b = true → row.state = .Closed := by
      intro hbt
      subst hbt
      change row.incarnation.state = .Closed
      cases hst : row.incarnation.state <;> rw [hst] at hb <;> cases ok_inj hb
    split at run
    · obtain rfl := (Prod.mk.inj (ok_inj run)).2
      exact unchanged H
    · rename_i hgo
      have hgo' : b = true ∧ row.reports.pending = false := by
        revert hgo; cases b <;> cases row.reports.pending <;> simp
      have hst : row.state = .Closed := hclosed hgo'.1
      have hpend : row.reports.pending = false := hgo'.2
      obtain ⟨b1, hb1, run⟩ := bind_ok_inv run
      split at run
      · -- no reset owed: take the row out
        rename_i hb1t
        subst hb1t
        have hrst : row.reset = .None := by
          cases hr : row.reset with
          | None => rfl
          | Owed => rw [hr] at hb1; cases ok_inj hb1
        obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_inv run
        obtain ⟨p1, _, run⟩ := bind_ok_inv run
        obtain ⟨⟨o1, t⟩, ht, run⟩ := bind_ok_inv run
        obtain rfl := (Prod.mk.inj (ok_inj run)).2
        refine ⟨[], ?_, (fun _ he => nomatch he), (fun hrec => by rw [List.append_nil]; exact hrec)⟩
        rw [List.append_nil]
        exact take_keeps p1 places H ho0 ⟨hst, hrst, hpend⟩ ht
      · -- a reset owed: flush it to the ring, then take the row out
        rename_i hb1f
        obtain ⟨ends, sq, tos, hop, tp, tv, te, hrst⟩ :
            ∃ ends sq tos hop tp tv te, row.reset = .Owed ends sq tos hop tp tv te := by
          cases hr : row.reset with
          | None => rw [hr] at hb1; cases ok_inj hb1; exact absurd rfl hb1f
          | Owed ends sq tos hop tp tv te => exact ⟨ends, sq, tos, hop, tp, tv, te, rfl⟩
        obtain ⟨os, hos, run⟩ := bind_ok_inv run
        rw [(owedLaw laws).as_ref] at hos
        obtain rfl := ok_inj hos
        split at run
        · obtain rfl := (Prod.mk.inj (ok_inj run)).2
          exact unchanged H
        · rename_i hroom
          have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
            have : ¬ ((Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val) := hroom
            rw [Slice.len_val] at this; omega
          have hslot : SlotSome mem s at_ row := by
            obtain ⟨_, -, ⟨hRows, -⟩, -, -⟩ := H.witness
            obtain ⟨n, hn, -⟩ := hRows.count_ok
            refine ⟨n, hn, ?_, ho0⟩
            by_contra hge
            have := laws.rows.2.2.1 s.rows n at_ hn (by omega)
            rw [ho0] at this; cases ok_inj this
          have heff : s.clock.val = max s.clock.val (callTime 0#u64) := by
            simp [callTime]
          obtain ⟨s_fl, hfl, -, hcnt_fl, hrow_fl, -, hRel_fl, hOT⟩ :=
            TcpLayerTopRowsInvPlusHost.step_flush_row_reset_owed_plus 0#u64 s.clock at_ row
              ends sq tos hop tp tv te H heff hslot hst hrst hcap
          obtain ⟨s1, hs1, run⟩ := bind_ok_inv run
          have hs1_eq : s1 = s_fl := ok_inj (hs1.symm.trans hfl)
          subst hs1_eq
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_inv run
          obtain ⟨p1, _, run⟩ := bind_ok_inv run
          obtain ⟨⟨o1, t⟩, ht, run⟩ := bind_ok_inv run
          obtain rfl := (Prod.mk.inj (ok_inj run)).2
          have hclock : r.clock l 0#u64 = r.latest l := by
            simp [Rfc.clock, callTime]
          refine ⟨_, take_keeps (row := { row with incarnation.state := .Closed, owes := false, reset := .None })
            p1 places hRel_fl (by rw [hrow_fl at_]; exact ite_eq_left rfl) ⟨rfl, rfl, hpend⟩ ht,
            ?_, ?_⟩
          · intro e he t' het
            simp only [List.mem_singleton] at he
            subst he
            have het' : some (r.clock l 0#u64) = some t' := het
            rw [← Option.some.inj het', hclock]
          · rw [← hclock]; exact hOT

#print axioms take_keeps
#print axioms unseat_keeps

end TcpLayerSeat
