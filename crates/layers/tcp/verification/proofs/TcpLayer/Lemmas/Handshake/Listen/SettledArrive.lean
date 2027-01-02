import TcpLayer.Effect.Output.TickSynReceived
import TcpLayer.Effect.RowKept.Arrive.ArriveOpenWith
import TcpLayer.Effect.RowKept.Arrive.ArriveSynSent
import TcpLayer.Effect.RowKept.Arrive.Reset
import TcpLayer.Effect.RowKept.Lib.SettleTakenSyn
import TcpLayer.Effect.RowKept.Output.Tick
import TcpLayer.Effect.Tcp.SettleTakenSynWaiter
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Handshake.Listen.Numbered
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStampsMtu
import TcpLayer.Lemmas.Timers.Rto.ExpireFloor

/-! # A segment on the row of a listener keeps `Settled`

A take ticks a row twice, before it looks for a listener and before the segment. The first tick may take a row from SYN-RECEIVED
back to LISTEN; the second, at the same time, does not (`listens_first`), for the retransmission timer waits. So the SYN that a
listener takes finds it in LISTEN, and the take chooses the number (`settled_of_segment`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpRowKept TcpLayerTopHandshakeListenSynTrace
open TcpLayerTickRowForTake (TickRun)
open TcpLayerTopDataGeneralRowWith (rowTick)

set_option autoImplicit false

namespace TcpLayerListener

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row next : conn.Conn B E} {now : U64}

/-- A row written with what `Stays` reads as it was. -/
theorem _root_.TcpRowKept.Stays.frame {seat : Seat} {after before same : conn.Conn B E} (stays : Stays seat after before)
    (number : numberReads same = numberReads after := by rfl) (retry : retryReads same = retryReads after := by rfl)
    (opening : Opening same → Opening after := by exact id)
    (sent : after.incarnation.send.max.val ≤ same.incarnation.send.max.val := by exact le_rfl) : Stays seat same before :=
  Stays.trans (fun _ _ => ⟨number, .same retry opening sent⟩) stays

/-- A row in SYN-RECEIVED whose SYN is not acknowledged, and whose retransmission timer runs a second or more. -/
structure Paced (row : conn.Conn B E) : Prop where
  una : row.incarnation.send.una.val ≤ row.incarnation.send.iss.val
  config : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded
  minimum : 1000 ≤ row.incarnation.rtt_config.minimum.val
  rto : 1000 ≤ row.incarnation.rtt.rto.val

theorem Paced.of_ran (was : Paced row) (ran : TcpEffect.TimersRan now row next) : Paced next := by
  have config := ran.config
  refine ⟨by rw [ran.una, ran.iss]; exact was.una, by rw [config]; exact was.config, ?_, by rw [config]; exact was.minimum, ?_⟩
  · rcases ran.rtt with same | ⟨syn, expired⟩
    · rw [same]; exact was.rtt
    · have bounds := (RttProofs.tcp_bounds _ was.config).2.2.1 _ syn was.rtt
      rwa [expired, WP.spec_ok] at bounds
  · rcases ran.rtt with same | ⟨syn, expired⟩
    · rw [same]; exact was.rto
    · exact RttProofs.expire_floor was.config was.rtt was.minimum expired

/-- The timers of a row that is still in SYN-RECEIVED after them keep it so. -/
theorem Paced.of_tick (paced : row.incarnation.state = .SynReceived → Paced row) (run : TickRun iR iM eR eM row now next)
    (taken : next.incarnation.state = .SynReceived) : Paced next := by
  unfold TickRun at run
  dsimp only at run
  split at run
  · next due =>
    have ran := TcpEffect.tick_syn_received run (TcpEffect.tickWakeDue_iff.mpr due) taken
    have was := paced (ran.state.symm.trans taken)
    refine Paced.of_ran ?_ ran
    exact ⟨was.una, was.config, was.rtt, was.minimum, was.rto⟩
  · obtain rfl := run
    have was := paced taken
    exact ⟨was.una, was.config, was.rtt, was.minimum, was.rto⟩

/-- **A row that was ticked at `now` goes back to LISTEN for no other tick of that time**. -/
theorem listens_of_ticked (paced : row.incarnation.state = .SynReceived → Paced row)
    (ticked : row.incarnation.state = .SynReceived → ∃ old, TickRun iR iM eR eM old now row)
    (may : TcpEffect.MayListen now row) : row.incarnation.state = .Listen := by
  obtain listens | ⟨taken, due, reached, -⟩ := may
  · exact listens
  obtain ⟨old, first⟩ := ticked taken
  unfold TickRun at first
  dsimp only at first
  split at first
  · next was =>
    have ran := TcpEffect.tick_syn_received first (TcpEffect.tickWakeDue_iff.mpr was) taken
    exact Bool.noConfusion (Library.ok_inj (reached.symm.trans
      (ran.later (Nat.lt_of_lt_of_le (by decide) (paced taken).rto))))
  · next early =>
    subst first
    exact (early (TcpEffect.tickWakeDue_iff.mp due)).elim

/-- **The second tick of a take finds no listener that the first did not**. -/
theorem listens_first (paced : row.incarnation.state = .SynReceived → Paced row)
    (ticked : row.incarnation.state = .SynReceived → ∃ old, TickRun iR iM eR eM old now row)
    (run : rowTick iR iM eR eM row now = ok next) (listens : next.incarnation.state = .Listen) :
    row.incarnation.state = .Listen := by
  unfold rowTick at run
  dsimp only at run
  split at run
  · have may := TcpEffect.tick_to_listen run listens fun taken => (paced taken).una
    exact listens_of_ticked paced ticked may
  · obtain rfl := Library.ok_inj run
    exact listens

/-- A reset closes the row, or a listener's goes back to LISTEN. -/
private theorem reset_over (run : arrive.Conn.reset iR iM eR eM row = ok next) : ¬ Opening next := by
  have kept {from_ out : conn.Conn B E} (refresh : conn.Conn.refresh_cold_mask iR iM eR eM from_ = ok out)
      (state : from_.incarnation.state = .Closed ∨ from_.incarnation.state = .Listen) : ¬ Opening { out with changed := true } := by
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM from_
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    rintro (is | is) <;> rcases state with was | was <;> cases is.symm.trans was
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen _ _ listen refresh => exact kept refresh (.inr (TcpEffect.state_of_back_to_listen listen))
  | close _ _ close _ _ _ refresh => exact kept refresh (.inl (TcpEffect.state_of_close_row close :))

/-- The row that took a SYN has not sent its own. -/
private theorem listen_fresh (lw : PoolProofs.Lawful iR iM) {key : Array U8 32#usize} {mss : Option U16} {scale : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {mtu : U32} {reply : arrive.Reply}
    (run : listen_with_mtu iR iM eR eM row key mss scale sack seg ends now mtu = ok (reply, next))
    (listens : row.incarnation.state = .Listen) :
    ¬ Opening next ∨ next.incarnation.state = .SynReceived ∧ TcpEffect.synUnsent next = true ∧
      next.incarnation.retrans.first_handoff = .None := by
  have same : ¬ Opening row := by rintro (is | is) <;> cases is.symm.trans listens
  rw [TcpEffect.listen_with_mtu_eq] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .inl same
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .inl same
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  case isFalse => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .inl same
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .inl same
  obtain ⟨accepted, accept, run⟩ := Library.bind_ok_inv run
  obtain ⟨i, stamped, run⟩ := Library.bind_ok_inv run
  have waits := And.intro (TcpEffect.accept_syn_with_mtu_named accept).2.1
    (And.intro (TcpLayerSynNumbered.accepted_waits lw accept).1
      (accept_syn_with_mtu_retrans_and_repair _ _ _ _ lw _ _ _ _ _ _ _ _ _ listens accept).2.2.1)
  split at run
  · obtain ⟨_, reset, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .inl (reset_over reset)
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    split at stamped
    · obtain ⟨_, -, stamped⟩ := Library.bind_ok_inv stamped
      obtain rfl := Library.ok_inj stamped
      exact .inr waits
    · obtain rfl := Library.ok_inj stamped
      exact .inr waits

/-- What a step of the clock's seat, which takes no SYN and sends nothing, leaves. -/
private theorem settled_of_kept {key : Array U8 32#usize} {micros : U64} {first : conn.Conn B E}
    (settled : Settled row ∧ Stays default row first) (kept : RowKept eM (Seat.clock key micros now) next row) :
    Settled next ∧ Stays default next first :=
  have ⟨after, stays⟩ := (kept.number.settled.resolve_left id) settled.1
  ⟨after, (stays.still id id).trans settled.2⟩

/-- A segment leaves a row `Settled`, and does not number it, or the row listened and took a SYN whose number is still to be chosen. -/
private theorem settled_of_arrive (lw : PoolProofs.Lawful iR iM) {key : Array U8 32#usize} {micros : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {bytes : Slice U8}
    {network : fictionet_proto_tcp.segment.Network} {source target : U16} {ce offers : Bool} {mtu : U32} {reply : arrive.Reply}
    (settled : Settled row)
    (run : arrive_row_with_mtu iR iM eR eM row key micros decoded seg bytes network source target ce offers now mtu =
      ok (reply, next)) :
    Settled next ∧ Stays default next row ∨ TcpEffect.AsksToOpen seg.flags ∧
      (∃ mid, rowTick iR iM eR eM row now = ok mid ∧ mid.incarnation.state = .Listen) ∧ next.incarnation.state = .SynReceived ∧
      TcpEffect.synUnsent next = true ∧ next.incarnation.retrans.first_handoff = .None := by
  rw [TcpEffect.arrive_row_with_mtu_eq] at run
  obtain ⟨out, handled, rfl⟩ := TcpEffect.thenWaits_inv run
  suffices taken : Settled out ∧ Stays default out row ∨ TcpEffect.AsksToOpen seg.flags ∧
      (∃ mid, rowTick iR iM eR eM row now = ok mid ∧ mid.incarnation.state = .Listen) ∧ out.incarnation.state = .SynReceived ∧
      TcpEffect.synUnsent out = true ∧ out.incarnation.retrans.first_handoff = .None from taken.imp_left (.imp_right .frame)
  obtain ⟨time, clock, run⟩ := Library.bind_ok_inv handled
  obtain ⟨due, reached, run⟩ := Library.bind_ok_inv run
  obtain ⟨t, tick, run⟩ := Library.bind_ok_inv run
  have ran : rowTick iR iM eR eM row now = ok t := by
    rw [TcpLayerTier1.reached_eq_le_lt] at reached
    obtain rfl := Library.ok_inj reached
    unfold rowTick
    split at clock <;> obtain rfl := Library.ok_inj clock <;> simp only [*, ↓reduceIte]
  have settled : Settled t ∧ Stays default t row := by
    have same : Settled row ∧ Stays default row row := ⟨settled, .refl⟩
    split at tick
    · exact settled_of_kept (key := key) (micros := micros) (now := now) (row := { row with now := time }) (same.imp_right .frame)
        (TcpRowKept.«fictionet_layer_tcp.output.Conn.tick» tick)
    · exact Library.ok_inj tick ▸ same.imp_right .frame
  have opened (run : arrive.Conn.arrive_open_with iR iM eR eM t decoded seg bytes ce offers = ok (reply, out)) :
      Settled out ∧ Stays default out row :=
    settled_of_kept (key := key) (micros := micros) (now := now) settled
      (TcpRowKept.«fictionet_layer_tcp.arrive.Conn.arrive_open_with» run)
  cases state : t.incarnation.state <;> simp only [state] at run
  case Closed =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .inl settled
  case Listen =>
    obtain ⟨ends, -, listened⟩ := Library.bind_ok_inv run
    have same : listen iR iM eR eM t key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg
        ends now = listen_with_mtu iR iM eR eM t key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted seg ends now 0#u32 :=
      (TcpEffect.listen_eq ..).trans (TcpEffect.listen_with_mtu_eq ..).symm
    have accepted : listen_with_mtu iR iM eR eM t key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted seg ends now mtu = ok (reply, out) := by
      split at listened
      · next none => exact none ▸ same ▸ listened
      · exact listened
    refine (listen_fresh lw accepted state).imp (fun past => ⟨.of_rest fun _ => past, .of_rest fun _ => past⟩) fun fresh => ?_
    have live : TcpEffect.Paired out.incarnation.state := by rw [fresh.1]; exact ⟨nofun, nofun⟩
    exact ⟨(((TcpEffect.listen_with_mtu_waiter accepted state).pair.live live).resolve_left fun was => was.1.2 state).2.1,
      ⟨_, ran, state⟩, fresh⟩
  case SynSent =>
    obtain ⟨unsent, asked, run⟩ := Library.bind_ok_inv run
    rw [TcpEffect.syn_unsent_eq] at asked
    obtain rfl := Library.ok_inj asked
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨chosen, seat, run⟩ := Library.bind_ok_inv run
    have numbered : RowKept eM (Seat.clock key micros now) chosen t := by
      split at seat
      · next due =>
        exact TcpRowKept.«fictionet_layer_tcp.seat_syn_iss» seat (by simp_all only [Bool.and_eq_true]) .refl
      · exact Library.ok_inj seat ▸ .same rfl rfl rfl
    have dialling : chosen.incarnation.state = .SynSent := by
      split at seat
      · exact (TcpEffect.seat_syn_iss_state seat).trans state
      · exact Library.ok_inj seat ▸ state
    exact .inl (settled_of_kept (key := key) (micros := micros) (now := now) (settled_of_kept settled numbered)
      (TcpRowKept.«fictionet_layer_tcp.arrive.Conn.arrive_syn_sent» run dialling))
  case TimeWait =>
    split at run
    · obtain ⟨_, last, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .inl (settled_of_kept (key := key) (micros := micros) (now := now) settled
        (TcpRowKept.«fictionet_layer_tcp.output.Conn.tick» last))
    · exact .inl (opened run)
  all_goals exact .inl (opened run)

/-- **A segment that a row takes leaves it `Settled`**, once the number of a SYN that it took is chosen, and only a SYN that
a listener takes gives a connection its number. A row in SYN-RECEIVED was ticked before a SYN came to it. -/
theorem settled_of_segment (lw : PoolProofs.Lawful iR iM) {key : Array U8 32#usize} {micros : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {bytes : Slice U8}
    {network : fictionet_proto_tcp.segment.Network} {source target : U16} {ce offers : Bool} {mtu : U32} {reply : arrive.Reply}
    {floor : Option U64} {last : conn.Conn B E} (settled : Settled row)
    (ticked : TcpEffect.AsksToOpen seg.flags → row.incarnation.state = .SynReceived →
      Paced row ∧ ∃ old, TickRun iR iM eR eM old now row)
    (run : arrive_row_with_mtu iR iM eR eM row key micros decoded seg bytes network source target ce offers now mtu =
      ok (reply, next))
    (settle : settle_taken_syn iR iM eR eM next row.incarnation.state floor key micros now = ok last) :
    Settled last ∧ (Stays default last row ∨ row.incarnation.state = .Listen ∧ TcpEffect.TookSyn key micros now last) := by
  rcases settled_of_arrive lw settled run with settled | ⟨asks, ⟨_, ran, listens⟩, taken, unsent, first⟩
  · exact (settled_of_kept settled (TcpRowKept.«fictionet_layer_tcp.settle_taken_syn» settle .refl)).imp_right .inl
  · have listens := listens_first (fun taken => (ticked asks taken).1) (fun taken => (ticked asks taken).2) ran listens
    have took := TcpEffect.settle_taken_syn_took unsent taken first (listens ▸ settle)
    exact ⟨fun _ => ⟨fun dials => (nomatch took.state.symm.trans dials), fun _ => took.isn⟩, .inr ⟨listens, took⟩⟩

/-- Without the first tick: the segment leaves the row as it was numbered, or its connection may be back in LISTEN by now. -/
theorem stays_of_segment (lw : PoolProofs.Lawful iR iM) {key : Array U8 32#usize} {micros : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {bytes : Slice U8}
    {network : fictionet_proto_tcp.segment.Network} {source target : U16} {ce offers : Bool} {mtu : U32} {reply : arrive.Reply}
    {floor : Option U64} {last : conn.Conn B E} (settled : Settled row) (paced : row.incarnation.state = .SynReceived → Paced row)
    (run : arrive_row_with_mtu iR iM eR eM row key micros decoded seg bytes network source target ce offers now mtu =
      ok (reply, next))
    (settle : settle_taken_syn iR iM eR eM next row.incarnation.state floor key micros now = ok last) :
    Settled last ∧ Stays default last row ∨ TcpEffect.MayListen now row := by
  refine (settled_of_arrive lw settled run).imp
    (settled_of_kept · (TcpRowKept.«fictionet_layer_tcp.settle_taken_syn» settle .refl)) fun ⟨_, ⟨_, ran, listens⟩, _⟩ => ?_
  unfold rowTick at ran
  dsimp only at ran
  split at ran
  · have may := TcpEffect.tick_to_listen ran listens fun taken => (paced taken).una
    exact may
  · obtain rfl := Library.ok_inj ran
    exact .inl listens

end TcpLayerListener
