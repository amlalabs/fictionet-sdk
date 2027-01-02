import TcpLayer.Lemmas.NoHangs.Fixed.Arrive
import TcpLayer.Lemmas.NoHangs.Fixed.Silent
import TcpLayer.Top.Calls.ArrivalLogs
import TcpLayer.Top.Join.ArriveOpens
import TcpLayer.Top.Join.OpeningWaits

/-! # An arrival keeps what waits at an opening, and what is known of the connections that are being opened -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerNoHangs TcpLayerTopJoin TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusPrepare (TickDeferredReceiptPlus)
open TcpTop (HandshakesKnown unopened_of_arrival)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h : List LayerEv} {ev : LayerEv}
  {now : U64} {b : Bl}

/-- A connection after an arrival was one before, or everything that is owed for its pair is marked. -/
private theorem opened_of_arrival (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (steady : ∀ ⦃i row⦄, SlotSome mem s i row → Steady row) (run : (tcpTakes mem).arrive s now b = ok (.Done, next)) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem next i row) :
    ∃ old, SlotSome mem s i old ∧ StaysOrOpens (fun ends => GoFirst mem next ends next.owed_len.val) old row := by
  cases TcpEffect.arrives_of_takes run with
  | plain run never =>
    obtain ⟨old, prior, stays⟩ := connections_of_ready before steady never run slot
    exact ⟨old, prior, stays.imp_right fun last four => (last four).imp_right False.elim⟩
  | @after _ _ mid may cleared run =>
    have rested {i row} (slot : SlotSome mem mid i row) := steady_of_resets laws cleared slot
    obtain ⟨old, between, stays⟩ := opened_of_arrive before deferred may cleared
      (fun _ _ slot => have ⟨_, prior, _, kept⟩ := rested slot; (kept (steady prior)).1) run slot
    obtain ⟨first, prior, held, kept⟩ := rested between
    have ring := ((resets_before_answer_kept (scope := .silent) laws cleared (.refl _)).queue _ before.clock_inv.owed_ring).1
    have queue := (arrive_ready_kept (scope := .silent) laws trivial run (Nat.zero_le _) (.refl _)).queue
    exact ⟨first, prior, .of_first held (kept (steady prior)).2.1
      (stays.imp_right fun last four => (last four).imp_right fun ⟨same, marked⟩ => same ▸ marked.stays ring queue le_rfl)⟩
  | left _ cleared =>
    obtain ⟨old, prior, held, kept⟩ := steady_of_resets laws cleared slot
    exact ⟨old, prior, .of_kept held kept.settled (steady prior)⟩

/-- While a connection's SYN is not acknowledged, it was there before the segment and the events do not open it, or they open it. -/
theorem logged_of_arrive (known : HandshakesKnown mem s log)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [ev]))
    (shape : ev = .below b ∨ ev = .offered b)
    {time : Nat} (at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At time es)
    (run : (tcpTakes mem).arrive s now b = ok (.Done, next)) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem next i row) (four : HasFourTuple row.state) (begins : ¬ TcpEffect.SynAnswered row) :
    OpenedBy mem s next log es i row := by
  obtain ⟨old, prior, -, last⟩ := opened_of_arrival before deferred (known.steady before) run slot
  rcases last four with ⟨same, stays⟩ | first
  · exact .inl ⟨⟨old, prior, same⟩, unopened_of_arrival known before after shape at_ prior slot same.named same.was four
      begins stays⟩
  · exact .of_first before after slot four first

/-- A connection that a segment opens finds what is owed for its pair marked. -/
theorem OpeningWaits.of_arrive (waits : OpeningWaits mem s log) (known : HandshakesKnown mem s log)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [ev]))
    (shape : ev = .below b ∨ ev = .offered b)
    {time : Nat} (at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At time es)
    (run : (tcpTakes mem).arrive s now b = ok (.Done, next)) : OpeningWaits mem next (log ++ es) :=
  waits.opened before (after.host_queue.owed_match.imp fun _ => And.left)
    (arrive_kept (scope := .silent) laws trivial run (Nat.zero_le _) (.refl _)).queue
    (logged_of_arrive known deferred before after shape at_ run)

/-- **What is known of the connections that are being opened, after an arrival.** -/
theorem _root_.TcpTop.HandshakesKnown.of_arrive (known : HandshakesKnown mem s log)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ [ev]))
    (shape : ev = .below b ∨ ev = .offered b)
    (run : (tcpTakes mem).arrive s now b = ok (.Done, next)) : HandshakesKnown mem next (log ++ es) where
  settled _ _ slot := (opened_of_arrival before deferred (known.steady before) run slot).choose_spec.2.1
  heeds := by
    by_cases error : ∃ proto e, ev = .below (.Upward (.Error proto e))
    · obtain ⟨proto, e, rfl⟩ := error
      obtain rfl : b = .Upward (.Error proto e) := by simpa [eq_comm] using shape
      refine known.heeds.of_error before after run fun i row slot four => ?_
      rw [TcpEffect.takes_arrive_plain (by simp)] at run
      obtain ⟨old, prior, -, last⟩ := connections_of_ready before (known.steady before) (fun ⟨_, _, is, _⟩ => nomatch is) run slot
      have ⟨same, _⟩ := (last four).resolve_right id
      exact ⟨old, prior, same.was, same.ends, fun past => (same.forward past).1⟩
    · exact known.heeds.kept before after fun proto e there => error ⟨proto, e, (List.mem_singleton.mp there).symm⟩

end TcpLayerTopInv
