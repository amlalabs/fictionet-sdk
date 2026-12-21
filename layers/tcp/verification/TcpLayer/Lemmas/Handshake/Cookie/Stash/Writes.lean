import TcpLayer.Lemmas.Handshake.Cookie.Stash.Reads
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Cookie.CookieOverflow

/-! # Calls of the general path that write the host but not the stash

A run of `queue_owed`, `owe_with_ts`, `tick_row_for_take` or
`cookie_overflow` on the host with the stash (`stash m s`) is the run on the
host without it, with the stash put on the host it leaves: none of them reads
or writes `cookie_ack_mtu`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem queueOwedRun_stash {s : Tcp M Bf Rn Rw Ow} {m : U32} {o : Owed} {r : Bool × Tcp M Bf Rn Rw Ow}
    (run : TcpEffect.QueueOwedRun mem (stash m s) o r) :
    ∃ t0, TcpEffect.QueueOwedRun mem s o (r.1, t0) ∧ r.2 = stash m t0 := by
  cases run with
  | full asMut noRoom => exact ⟨_, .full asMut noRoom, rfl⟩
  | queued asMut room sum wrap write grow => exact ⟨_, .queued asMut room sum wrap write grow, rfl⟩

theorem queue_owed_stash {s : Tcp M Bf Rn Rw Ow} {m : U32} {o : Owed} {b : Bool} {t : Tcp M Bf Rn Rw Ow}
    (h : Tcp.queue_owed mem (stash m s) o = ok (b, t)) :
    ∃ t0, Tcp.queue_owed mem s o = ok (b, t0) ∧ t = stash m t0 := by
  obtain ⟨t0, run, e⟩ := queueOwedRun_stash mem ((TcpEffect.queue_owed_effect mem _ o (b, t)).mp h)
  exact ⟨t0, (TcpEffect.queue_owed_effect mem s o _).mpr run, e⟩

theorem owe_with_ts_stash {s : Tcp M Bf Rn Rw Ow} {m : U32} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsp : Bool} {tsv tse : U32} {t : Tcp M Bf Rn Rw Ow}
    (h : Tcp.owe_with_ts mem (stash m s) ends reply tos hop tsp tsv tse = ok t) :
    ∃ t0, Tcp.owe_with_ts mem s ends reply tos hop tsp tsv tse = ok t0 ∧ t = stash m t0 := by
  have back := fun t0 run => (TcpEffect.owe_with_ts_effect mem s ends reply tos hop tsp tsv tse t0).mpr run
  cases (TcpEffect.owe_with_ts_effect mem _ ends reply tos hop tsp tsv tse t).mp h with
  | none e => exact ⟨s, back _ (.none e), rfl⟩
  | advise e => exact ⟨_, back _ (.advise e), rfl⟩
  | reset e q =>
    obtain ⟨t0, q0, e0⟩ := queueOwedRun_stash mem q
    exact ⟨t0, back _ (.reset (r := (_, t0)) e q0), e0⟩
  | resetAck e q =>
    obtain ⟨t0, q0, e0⟩ := queueOwedRun_stash mem q
    exact ⟨t0, back _ (.resetAck (r := (_, t0)) e q0), e0⟩

theorem tick_row_for_take_stash {s : Tcp M Bf Rn Rw Ow} {m : U32} {at_ : Usize} {now : U64}
    {b : Bool} {t : Tcp M Bf Rn Rw Ow}
    (h : Tcp.tick_row_for_take mem (stash m s) at_ now = ok (b, t)) :
    ∃ t0, Tcp.tick_row_for_take mem s at_ now = ok (b, t0) ∧ t = stash m t0 := by
  have back := fun b0 t0 run => (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b0 t0).mpr run
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem _ at_ now b t).mp h with
  | vacant slot => exact ⟨_, back _ _ (.vacant slot), rfl⟩
  | live slot run => exact ⟨_, back _ _ (.live slot run), rfl⟩

theorem cookie_overflow_stash {s : Tcp M Bf Rn Rw Ow} {m : U32}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {now : U64} {mtu : U32} {x : Option Arrived} {t : Tcp M Bf Rn Rw Ow}
    (h : cookie.Tcp.cookie_overflow mem (stash m s) network decoded sg now mtu = ok (x, t)) :
    ∃ t0, cookie.Tcp.cookie_overflow mem s network decoded sg now mtu = ok (x, t0) ∧
      t = stash m t0 := by
  have back := fun r run =>
    (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded sg now mtu r).mpr run
  have slotS := fun {o : Option Usize} (e : Tcp.persistent_listener_slot mem (stash m s) network
      decoded.fields.destination_port = ok o) => persistent_listener_slot_stash mem s m network _ e
  cases (TcpEffect.Cookie.cookie_overflow_effect mem _ network decoded sg now mtu (x, t)).mp h with
  | noKey k => exact ⟨s, back _ (.noKey k), rfl⟩
  | unbound k slot => exact ⟨s, back _ (.unbound k (slotS slot)), rfl⟩
  | held k slot e ns c => exact ⟨s, back _ (.held k (slotS slot) e ns c), rfl⟩
  | stray k slot e ns c => exact ⟨s, back _ (.stray k (slotS slot) e ns c), rfl⟩
  | mapped k slot e sy mp => exact ⟨s, back _ (.mapped k (slotS slot) e sy mp), rfl⟩
  | noRoute k slot e sy d sm um => exact ⟨s, back _ (.noRoute k (slotS slot) e sy d sm um), rfl⟩
  | noBucket k slot e sy d r a um => exact ⟨s, back _ (.noBucket k (slotS slot) e sy d r a um), rfl⟩
  | queued k slot e sy d r a q um =>
    obtain ⟨t0, q0, e0⟩ := queue_owed_stash mem q
    exact ⟨t0, back _ (.queued k (slotS slot) e sy d r a q0 um), e0⟩
  | full k slot e sy d r a q um =>
    obtain ⟨t0, q0, e0⟩ := queue_owed_stash mem q
    exact ⟨t0, back _ (.full k (slotS slot) e sy d r a q0 um), e0⟩

/-- For a segment that is not a bare <SYN>, `cookie_overflow` does not read
the device MTU. -/
theorem cookie_overflow_mtu {s : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {now : U64} {mtu mtu' : U32} {r : Option Arrived × Tcp M Bf Rn Rw Ow}
    (notSyn : TcpEffect.Cookie.synOnly sg ≠ arrive.SYN)
    (h : cookie.Tcp.cookie_overflow mem s network decoded sg now mtu = ok r) :
    cookie.Tcp.cookie_overflow mem s network decoded sg now mtu' = ok r := by
  have back := fun r run =>
    (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded sg now mtu' r).mpr run
  cases (TcpEffect.Cookie.cookie_overflow_effect mem _ network decoded sg now mtu r).mp h with
  | noKey k => exact back _ (.noKey k)
  | unbound k slot => exact back _ (.unbound k slot)
  | held k slot e ns c => exact back _ (.held k slot e ns c)
  | stray k slot e ns c => exact back _ (.stray k slot e ns c)
  | mapped _ _ _ sy _ => exact absurd sy notSyn
  | noRoute _ _ _ sy _ _ _ => exact absurd sy notSyn
  | noBucket _ _ _ sy _ _ _ _ => exact absurd sy notSyn
  | queued _ _ _ sy _ _ _ _ _ => exact absurd sy notSyn
  | full _ _ _ sy _ _ _ _ _ => exact absurd sy notSyn

end TcpLayerCookieStash
