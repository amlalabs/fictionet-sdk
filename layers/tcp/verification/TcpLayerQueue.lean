import TcpLayerQueue.Base
import TcpLayerQueue.Keep
import TcpLayerQueue.Walk

/-! # The reset queue stays in its arena: `arrive` and the API

`TcpLayerQueue.Base` defines the queue (`QueueOk`, `HostOk`) and proves its
two writers and the `emit` and `prepare` side keep it. This file proves the
same for `arrive` (`take_general_queue`, `take_queue`, `report_queue`,
`arrive_queue`) and the API (`call_queue`, `connect_queue`, `listen_queue`,
`new_queue`). The long `do` blocks of `take_general`, `take`, `connect` and
`listen` are walked by `qwalk`, which closes each result from the lemma of
the step that made its state. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQueue

open TcpLayerQueueWalk

open TcpLayerArrive (bind_ok_inv ok_inj add_ok sub_ok)

section host
variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

theorem tick_row_for_take_queue (s : Tcp M Bf Rn Rw Ow Ls) (at' : Usize) (now : U64) b s'
    (hq : HostOk lw s) (h : Tcp.tick_row_for_take mem s at' now = ok (b, s')) : HostOk lw s' := by
  unfold Tcp.tick_row_for_take at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨t, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨self1, _⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq1 : HostOk lw self1 := by
    split at h1
    · obtain ⟨⟨_, self2⟩, hset, h1⟩ := bind_ok_inv h1
      simp only [uncurry] at h1
      have e := (Prod.mk.inj (ok_inj h1)).1; subst e
      exact settle_listen_queue lw _ _ _ _ hset hq
    · have e := (Prod.mk.inj (ok_inj h1)).1; subst e; exact hq
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have hq2 : HostOk lw self2 := by
    split at h2 <;> (rw [← ok_inj h2]; exact hq1)
  apply ite_ok h <;> (intro h; rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq2)

/-! ### Steps the native batch added to `arrive`

The listener, cookie and flow-table steps keep the queue's three fields
(`TcpLayerQueueKeep`); `owe_cookie` owes a cookie SYN-ACK through the ring
the way `owe_with_ts` owes a reset. -/

theorem queue_of_kept {s s' : Tcp M Bf Rn Rw Ow Ls} (k : TcpLayerQueueKeep.Kept s s')
    (hq : HostOk lw s) : HostOk lw s' := by
  obtain ⟨a, b, c⟩ := k
  unfold HostOk QueueOk
  rw [a, b, c]
  exact hq

theorem find_for_queue (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) o s' (hq : HostOk lw s) (h : Tcp.find_for mem s net sp dp = ok (o, s')) :
    HostOk lw s' :=
  queue_of_kept lw (TcpLayerQueueKeep.find_for_kept s net sp dp o s' h) hq

theorem find_admitted_queue (s : Tcp M Bf Rn Rw Ow Ls)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) o s' (hq : HostOk lw s)
    (h : listener.Tcp.find_admitted mem s net sp dp = ok (o, s')) : HostOk lw s' :=
  queue_of_kept lw (TcpLayerQueueKeep.find_admitted_kept s net sp dp o s' h) hq

theorem cookie_room_queue (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (seg : arrive.Seg) (sp dp : U16) (now : U64) o s' (hq : HostOk lw s)
    (h : cookie.Tcp.cookie_room mem s net seg sp dp now = ok (o, s')) : HostOk lw s' :=
  queue_of_kept lw (TcpLayerQueueKeep.cookie_room_kept s net seg sp dp now o s' h) hq

theorem cookie_open_queue (s : Tcp M Bf Rn Rw Ow Ls) (at' : Usize)
    (net : fictionet_proto_tcp.segment.Network) (seg : arrive.Seg) (sp dp : U16) (now : U64) b s'
    (hq : HostOk lw s) (h : cookie.Tcp.cookie_open mem s at' net seg sp dp now = ok (b, s')) :
    HostOk lw s' :=
  queue_of_kept lw (TcpLayerQueueKeep.cookie_open_kept s at' net seg sp dp now b s' h) hq

theorem file_queue (s s' : Tcp M Bf Rn Rw Ow Ls) (at' : Usize) (hq : HostOk lw s)
    (h : Tcp.file mem s at' = ok s') : HostOk lw s' :=
  queue_of_kept lw (TcpLayerQueueKeep.file_kept s s' at' h) hq

theorem admit_listen_queue (s : Tcp M Bf Rn Rw Ow Ls) (at' : Usize) x s' (hq : HostOk lw s)
    (h : listener.Tcp.admit_listen mem s at' = ok (x, s')) : HostOk lw s' :=
  queue_of_kept lw (TcpLayerQueueKeep.admit_listen_kept s at' x s' h) hq

theorem owe_cookie_queue (s : Tcp M Bf Rn Rw Ow Ls) (listener : Usize)
    (net : fictionet_proto_tcp.segment.Network) (seg : arrive.Seg)
    (options : fictionet_proto_tcp.segment.Summary) (sp dp : U16) (now : U64) b s'
    (h : cookie.Tcp.owe_cookie mem s listener net seg options sp dp now = ok (b, s'))
    (hq : HostOk lw s) : HostOk lw s' := by
  obtain ⟨back, hm, hback⟩ := lw.as_mut s.owed
  have keep : ∀ x : Slice Owed, x.length = (lw.view s.owed).length → ∀ n : Usize,
      n.val ≤ (lw.view s.owed).length →
      QueueOk lw (back x) s.owed_start n := by
    intro x hx n hn
    unfold QueueOk
    rw [hback x hx, hx]
    exact ⟨hq.1, hn⟩
  unfold cookie.Tcp.owe_cookie at h
  split at h
  · finp
  · obtain ⟨o, _, h⟩ := bind_ok_inv h
    cases o with
    | none => finp
    | some row =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨places, bk⟩, hm', h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      rw [hm] at hm'
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hm')
      subst e1 e2
      split at h
      · rw [← (Prod.mk.inj (ok_inj h)).2]
        exact keep _ rfl _ hq.2
      · rename_i hn
        have hlt : s.owed_len.val < (lw.view s.owed).length := by
          have : ¬ (Slice.len (lw.view s.owed)).val ≤ s.owed_len.val := hn
          rw [Slice.len_val] at this
          omega
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
        obtain ⟨n, hn, h⟩ := bind_ok_inv h
        rw [← (Prod.mk.inj (ok_inj h)).2]
        have := add_ok _ _ _ hn
        exact keep _ (update_len hp1) _ (by simp only [this]; simp; omega)

theorem overflow_queue (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (seg : arrive.Seg) (options : fictionet_proto_tcp.segment.Summary) (sp dp : U16) (now : U64)
    o s' (hq : HostOk lw s)
    (h : cookie.Tcp.overflow mem s net seg options sp dp now = ok (o, s')) : HostOk lw s' := by
  unfold cookie.Tcp.overflow at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · finp
  · obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have q1 := queue_of_kept lw (TcpLayerQueueKeep.listener_of_peer_kept _ _ _ _ _ h1) hq
    obtain ⟨cf, _, h⟩ := bind_ok_inv h
    cases cf with
    | Continue val =>
      obtain ⟨⟨_, s2⟩, h2, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have q2 := owe_cookie_queue lw _ _ _ _ _ _ _ _ _ _ h2 q1
      split at h <;> (rw [← (Prod.mk.inj (ok_inj h)).2]; exact q2)
    | Break r =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      rw [← (Prod.mk.inj (ok_inj h)).2]
      exact q1

end host

/-- The queue of the state a host step `hx : f s … = ok x` returns, for the
steps `f` that keep the queue; `qhead` picks the lemma by the head of `f`. -/
syntax "qcall " term:max ident : tactic

/-- One step of `qwalk`: from `hx : m = ok x`, the queue of the state in `x`,
by `qcall` or, for a compound `m` (an `if`, a `match` or a `do` block bound
by `←`), by walking `m`. -/
syntax "qstep " term:max ident ident : tactic

/-- Walk a `do` block `h : body = ok r` of the host down to its results,
taking every branch of each `if` and `match`, and close each result's queue
from the queue of the state it returns. -/
syntax "qwalk " term:max ident : tactic

macro_rules
  | `(tactic| qcall $lw:term $hx:ident) => `(tactic| first
      | (qhead $hx Tcp.step_clock; have := step_clock_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx listener.Tcp.find_admitted;
          have := find_admitted_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx cookie.Tcp.cookie_room;
          have := cookie_room_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx cookie.Tcp.overflow; have := overflow_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx Tcp.owe_with_ts; have := owe_with_ts_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx Tcp.tick_row_for_take;
          have := tick_row_for_take_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx Tcp.find_for; have := find_for_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx cookie.Tcp.cookie_open;
          have := cookie_open_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx Tcp.settle_listen;
          have := settle_listen_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx Tcp.file; have := file_queue $lw (h := $hx) (hq := by assumption))
      | (qhead $hx listener.Tcp.admit_listen;
          have := admit_listen_queue $lw (h := $hx) (hq := by assumption)))

macro_rules
  | `(tactic| qstep $lw:term $hx:ident $x:ident) => `(tactic| first
      | qcall $lw $hx
      | (qbind $hx; have : HostOk $lw $x := by qwalk $lw $hx)
      | (qite $hx; have : HostOk $lw $x := by qwalk $lw $hx)
      | (have : HostOk $lw $x := by qcase $hx; qwalk $lw $hx))

macro_rules
  | `(tactic| qwalk $lw:term $h:ident) => `(tactic| (have hw := $h; clear $h; repeat' (first
      | (qdone hw; first
          | (have e := (Prod.mk.inj (ok_inj hw)).2; subst e; assumption)
          | (have e := ok_inj hw; subst e; assumption))
      | (qite hw; refine ite_ok hw (fun hw => ?_) (fun hw => ?_))
      | (qbind hw; obtain ⟨x, hx, hw⟩ := bind_ok_inv hw; try (qstep $lw hx x))
      | (qcall $lw hw; assumption)
      | (qcase hw)
      | (split at hw))))

section host
variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

theorem take_general_queue (s : Tcp M Bf Rn Rw Ow Ls) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take_general mem s n bytes syns ce now = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.take_general at h
  qwalk lw h

end host

macro_rules
  | `(tactic| qcall $lw:term $hx:ident) => `(tactic|
      (qhead $hx Tcp.take_general; have := take_general_queue $lw (h := $hx) (hq := by assumption)))

section host
variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

theorem take_queue (s : Tcp M Bf Rn Rw Ow Ls) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take mem s n bytes syns now = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.take at h
  qwalk lw h

theorem take_with_ce_queue (s : Tcp M Bf Rn Rw Ow Ls) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take_with_ce mem s n bytes syns ce now = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.take_with_ce at h
  apply ite_ok h
  · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ hq h
  · intro h; exact take_queue lw _ _ _ _ _ _ _ hq h

theorem report_queue (s s' : Tcp M Bf Rn Rw Ow Ls)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hq : HostOk lw s) (h : Tcp.report mem s e = ok s') : HostOk lw s' := by
  unfold Tcp.report at h
  apply ite_ok h
  · intro h; fins
  · intro h
    obtain ⟨bs, _, h⟩ := bind_ok_inv h
    apply ite_ok h
    · intro h; fins
    · intro h
      obtain ⟨quoted, _, h⟩ := bind_ok_inv h
      apply ite_ok h
      · intro h; fins
      · intro h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none => fins
        | some p =>
          obtain ⟨src, dst⟩ := p
          obtain ⟨o1, _, h⟩ := bind_ok_inv h
          cases o1 with
          | none => fins
          | some network =>
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; fins
            · intro h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              -- the octets and shifts of the quoted ports and sequence number
              iterate 26 obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨o2, _, h⟩ := bind_ok_inv h
              cases o2 with
              | none => fins
              | some at' =>
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                obtain ⟨⟨o3, bk⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                cases o3 with
                | none => fins
                | some row =>
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨⟨returned, listen⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨next, hnext, h⟩ := bind_ok_inv h
                  have nextQueue : HostOk lw next := by
                    split at hnext
                    · obtain ⟨⟨_, placed⟩, settle, hnext⟩ := bind_ok_inv hnext
                      simp only [uncurry] at hnext
                      rw [← ok_inj hnext]
                      exact settle_listen_queue lw _ _ _ _ settle hq
                    · rw [← ok_inj hnext]
                      exact hq
                  split at h <;> rw [← ok_inj h] <;> exact nextQueue

/-- The trait's `arrive` keeps the queue. -/
theorem arrive_queue (s : Tcp M Bf Rn Rw Ow Ls) (now : U64)
    (b : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) a s'
    (hq : HostOk lw s)
    (h : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now b = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive at h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have e := (Prod.mk.inj (ok_inj h)).2; subst e
        exact step_clock_queue lw _ _ _ _ hq hsc
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        apply ite_ok h
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            have e := (Prod.mk.inj (ok_inj h)).2
            subst e
            exact take_with_ce_queue lw _ _ _ _ _ _ _ _ hq h1
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            have e := (Prod.mk.inj (ok_inj h)).2
            subst e
            exact take_queue lw _ _ _ _ _ _ _ hq h1
        · intro h
          obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          have e := (Prod.mk.inj (ok_inj h)).2
          subst e
          exact step_clock_queue lw _ _ _ _ hq hsc
    · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have hq := step_clock_queue lw _ s0 _ _ hq hsc
      obtain ⟨s1, h1, h⟩ := bind_ok_inv h
      have e := (Prod.mk.inj (ok_inj h)).2
      subst e
      exact report_queue lw _ _ _ hq h1
  all_goals
    obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have e := (Prod.mk.inj (ok_inj h)).2; subst e
    exact step_clock_queue lw _ _ _ _ hq hsc

theorem call_queue (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) (nm : Name)
    (c : fictionet_interface_streams.Call SendParams) x s'
    (hq : HostOk lw s) (h : Tcp.call mem s now nm c = ok (x, s')) : HostOk lw s' := by
  unfold Tcp.call at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  split at h
  · finp
  · split at h
    · finp
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> finp

theorem flush_row_reset_queue (s s' : Tcp M Bf Rn Rw Ow Ls) (at' : Usize)
    (hq : HostOk lw s) (h : Tcp.flush_row_reset mem s at' = ok s') : HostOk lw s' := by
  unfold Tcp.flush_row_reset at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  split at h
  · fins
  · split at h
    · fins
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact owe_with_ts_queue lw _ s' _ _ _ _ _ _ _ h hq

theorem connect_queue (s : Tcp M Bf Rn Rw Ow Ls) (at' : Usize) (ends : conn.Ends) (now : U64) x s'
    (hq : HostOk lw s) (h : Tcp.connect mem s at' ends now = ok (x, s')) : HostOk lw s' := by
  unfold Tcp.connect at h
  qwalk lw h

theorem listen_queue (s : Tcp M Bf Rn Rw Ow Ls) (at' : Usize) (port : U16) (bound : conn.Bound) x s'
    (hq : HostOk lw s) (h : Tcp.listen mem s at' port bound = ok (x, s')) : HostOk lw s' := by
  unfold Tcp.listen at h
  qwalk lw h

theorem with_listeners_queue (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow Ls)
    (key : Std.Array U8 32#usize) (listeners : Ls) (s : Tcp M Bf Rn Rw Ow Ls)
    (h : Tcp.with_listeners mem config arenas key listeners = ok (some s)) : HostOk lw s := by
  unfold Tcp.with_listeners at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · exact absurd (ok_inj h) (by simp)
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact absurd (ok_inj h) (by simp)
    · rw [lw.as_ref, bind_ok] at h
      simp only at h
      split at h
      · exact absurd (ok_inj h) (by simp)
      · rename_i hcond
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          have e := Option.some.inj (ok_inj h)
          subst e
          have hpos : (lw.view arenas.owed).length ≠ 0 := by
            intro z
            apply hcond
            have hz : Slice.len (lw.view arenas.owed) = 0#usize := by
              apply UScalar.eq_of_val_eq
              rw [Slice.len_val, z]
              simp
            simp [hz]
          have h0 : (0#usize).val = 0 := by simp
          show (0#usize).val < (lw.view arenas.owed).length ∧
            (0#usize).val ≤ (lw.view arenas.owed).length
          exact ⟨by omega, by omega⟩
        · exact absurd (ok_inj h) (by simp)

theorem new_queue (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow Ls)
    (key : Std.Array U8 32#usize) (s : Tcp M Bf Rn Rw Ow Ls)
    (h : Tcp.new mem config arenas key = ok (some s)) : HostOk lw s := by
  unfold Tcp.new at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  exact with_listeners_queue lw config arenas key _ s h

end host

end TcpLayerQueue
