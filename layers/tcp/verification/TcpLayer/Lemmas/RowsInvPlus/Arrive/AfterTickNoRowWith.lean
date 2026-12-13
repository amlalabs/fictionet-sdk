import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveTransportClosedWith
import TcpLayer.Step.Data.Arrive.Cookie.ArriveTransportCookieWith
import TcpLayer.Lemmas.Cookie.OverflowCases
import TcpLayer.Lemmas.Cookie.OverflowUntaken
import TcpLayer.Lemmas.Queue.OwedWriteback
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # The second no-row exit, at a named witness, at any cookie key

The first lookup found a row, its tick closed it, and the second lookup on the
host `after` the tick left found no row (`lib.rs`, the `find_for` after
`tick_row_for_take`). `take_general` then asks `cookie_overflow` on `after` at
the clock the call stepped to, as a take on `after` that found no row does
(`take_general_after_tick_no_match_eq`), so the step is stated from `after`:
the relation there with the log the tick left, the witness `cs`, and the
second lookup's `none` (finish plan 2.3 item 2).

`after_tick_no_row_with` splits on what `cookie_overflow` answers
(`overflow_cases`, at any cookie key):

* nothing, with room in the owed ring: the CLOSED path
  (`arrive_transport_closed_with`);
* nothing, with the ring full: `Untaken`, the host unchanged;
* a queued cookie <SYN,ACK>: `arrive_transport_cookie_with`;
* a held confirmation: `arrive_transport_cookie_held_with`;
* the ring full at a cookie: `Untaken`, the arena written back
  (`owed_writeback`).

Each outcome keeps the row table and the witness (`RowsSameAt`). An `Untaken`
outcome says the ring was full and relates the host to the offered record.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopArriveOver
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The relation with an offered record appended: an offered record adds no
host input. -/
theorem tcpTopRel_offered {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} (kept : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    TcpTopRel mem laws config key cookieKey deviceMtu s l (h ++ [.offered b]) := by
  refine { kept with kept := { kept.kept with below := ?_, above := ?_, up := ?_, down := ?_ } }
  · simpa [tookBelow_append, tookBelow] using kept.kept.below
  · simpa [tookAbove_append, tookAbove] using kept.kept.above
  · simpa only [ups_append, show ups ([.offered b] : List LayerEv) = [] from rfl,
      List.append_nil] using kept.kept.up
  · simpa only [downs_append, show downs ([.offered b] : List LayerEv) = [] from rfl,
      List.append_nil] using kept.kept.down

/-- The second no-row exit at the witness `cs` of the host `after` the tick
left: the take on `after` at its clock answers with the row table and the
witness kept, either taking the record (CLOSED, a cookie queued, a
confirmation held) or leaving it offered (`Untaken`, the owed ring full). -/
theorem after_tick_no_row_with {after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    (clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (syns : syns_of dg = ok sy) (mark : TcpEffect.dgCe dg = ce)
    (keepsSyn : syn_ignored decoded.fields.flags sy net = ok false)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (unmatched : Tcp.find_for mem after net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu after cs l)
    (nb : NotBeforeInv deviceMtu mem laws after cs l) (due : DueInv deviceMtu mem laws after cs l) :
    (∃ r next suffix, Tcp.take_general mem after net bytes sy ce clock = ok (r, next) ∧
      RowsSameAt mem laws config key cookieKey deviceMtu after cs next (l ++ suffix)
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l suffix
        clock.val clock.val) ∨
    (after.owed_len.val = ((owedLaw laws).view after.owed).length ∧
      ∃ next, Tcp.take_general mem after net bytes sy ce clock = ok (.Untaken, next) ∧
        RowsSameAt mem laws config key cookieKey deviceMtu after cs next l
          (h ++ [.offered (.Upward (.Transport proto dg))])) := by
  obtain ⟨src', dst', net', bytes', sy', ce', input, addresses', network', data', syns', mark',
    inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, finish⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'
  obtain rfl := ok_inj data'
  rw [syns] at syns'
  obtain rfl := ok_inj syns'
  rw [mark] at mark'
  obtain rfl := ok_inj mark'
  have localAddress : input.facts.broadcastDestination = false := broadcast.trans unicast
  obtain ⟨segment, received, header, rep⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have htake_arr : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem after net bytes sy true clock
       else Tcp.take mem after net bytes sy clock) = ok (r, next) →
      (tcpTakes mem).arrive after clock (.Upward (.Transport proto dg)) = ok (.Done, next) :=
    fun r next run => finish after next clock r localAddress run
  -- The take, read as `take_general` on `after`.
  have general : ∀ {r : Arrived} {next : Tcp M Bf Rn Rw Ow},
      (if ce then Tcp.take_with_ce mem after net bytes sy true clock
       else Tcp.take mem after net bytes sy clock) = ok (r, next) →
      Tcp.take_general mem after net bytes sy ce clock = ok (r, next) := by
    intro r next run
    have took : Tcp.take_with_ce mem after net bytes sy ce clock = ok (r, next) := by
      cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true,
        ↓reduceIte] using run
    rwa [TcpLayerTopCloseArriveUntaken.take_with_ce_no_match_eq mem after net bytes sy ce clock
      decode unmatched] at took
  have suffixClock :
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l clock = clock.val := by
    unfold Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter]
    exact max_eq_right (TcpLayerStepClock.callTime_le clock)
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨sg, hsg, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have keep : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact keepsSyn
  have stepAfter : Tcp.step_clock mem after clock = ok (clock, after) :=
    TcpLayerStepClock.step_clock_at_clock mem clockAfter
  have selfClock : ({ after with clock := clock } : Tcp M Bf Rn Rw Ow) = after := by
    have c : after.clock = clock := clockAfter
    cases after
    simp only [Tcp.mk.injEq, true_and, and_true]
    exact c.symm
  have clocked : Tcp.step_clock mem after clock = ok (clock, { after with clock := clock }) := by
    rw [selfClock]; exact stepAfter
  obtain ⟨n, hn, -⟩ := rows.count_ok
  have hci := prior.clock_inv
  obtain ⟨⟨r, s2⟩, hov⟩ := TcpLayerCookieTotal.cookie_overflow_total (laws := laws) after net decoded
    sg clock 0#u32 hn hci.owed_cap_ok hci.owed_start_lt hci.owed_len_le
  -- Any host that reads as `after` answers as `after` does.
  have twin : ∀ {x : Arrived} {t2 : Tcp M Bf Rn Rw Ow},
      cookie.Tcp.cookie_overflow mem after net decoded sg clock 0#u32 = ok (some x, t2) →
      ∀ (eff' : U64) (s0' : Tcp M Bf Rn Rw Ow) (sg' : arrive.Seg),
        Tcp.step_clock mem after clock = ok (eff', { after with clock := eff' }) →
        TcpRowsEquiv mem s0' { after with clock := eff' } →
        arrive.seg_of decoded (Slice.len bytes) = ok sg' →
        ∃ t2', cookie.Tcp.cookie_overflow mem s0' net decoded sg' eff' 0#u32 = ok (some x, t2') := by
    intro x t2 hx eff' s0' sg' c' e' g'
    obtain rfl := (Prod.mk.inj (ok_inj (stepAfter.symm.trans c'))).1
    obtain rfl := ok_inj (hsg.symm.trans g')
    obtain ⟨o', os', ol', -, -, -, -, -, -, -, -, -, cnt', row', -, ck', csa'⟩ := e'
    exact TcpLayerCookieCongr.overflow_some_congr (b := after) cnt' row' ck' csa'.1 o' os' ol' hx
  rcases TcpLayerCookieCongr.overflow_cases (laws := laws) hov with
    ⟨hr, hs2⟩ | hr | ⟨hr, -⟩ | ⟨hr, hview, hshape⟩
  · -- No answer: CLOSED with room, else `Untaken`.
    subst hr; rw [hs2] at hov
    have hnone : TcpLayerCookieCongr.OverflowNone mem after clock net decoded bytes :=
      TcpLayerCookieCongr.overflowNone_of_one clocked
        (by rw [selfClock]; exact tcpRowsEquiv_refl mem after) hsg hov
    by_cases room : after.owed_len.val < ((owedLaw laws).view after.owed).length
    · obtain ⟨next, suffix, raw, same, atTime, onTime⟩ :=
        arrive_transport_closed_with clock proto dg src dst net bytes sy ce input decoded segment
          prior network decode syns keepsSyn unmatched room wire header inputBytes inputLocal
          localAddress broadcast sourceValid pairNet below hnone reads rows nb due
      rw [suffixClock] at atTime onTime
      exact .inl ⟨.Closed, next, suffix, general raw, same, atTime, onTime⟩
    · have full : after.owed_len.val = ((owedLaw laws).view after.owed).length := by
        have := hci.owed_len_le; omega
      have fullEq : after.owed_len = Slice.len ((owedLaw laws).view after.owed) :=
        UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact full)
      exact .inr ⟨full, after, TcpLayerTakeGeneral.of_run mem (.kept stepAfter decode hsg keep
        (.untaken unmatched hov ((owedLaw laws).as_ref after.owed) fullEq)),
        tcpTopRel_offered prior, rfl, fun _ => rfl, reads, rows, nb, due⟩
  · -- A cookie <SYN,ACK> queued.
    subst hr
    obtain ⟨next, suffix, -, raw, same, atTime, onTime⟩ :=
      arrive_transport_cookie_with clock proto dg src dst net bytes sy ce input decoded segment
        prior network decode syns keepsSyn unmatched wire header rep inputBytes inputLocal
        localAddress broadcast sourceValid pairNet below htake_arr (twin hov) reads rows nb due
    rw [suffixClock] at atTime onTime
    exact .inl ⟨.Cookie, next, suffix, general raw, same, atTime, onTime⟩
  · -- A confirmation held.
    subst hr
    obtain ⟨next, suffix, -, raw, same, atTime, onTime⟩ :=
      TcpLayerStepCookieHeld.arrive_transport_cookie_held_with clock proto dg src dst net bytes sy
        ce input decoded segment prior network decode syns keepsSyn unmatched wire header
        inputBytes inputLocal localAddress broadcast sourceValid pairNet below htake_arr
        (twin hov) reads rows nb due
    rw [suffixClock] at atTime onTime
    exact .inl ⟨.Dropped, next, suffix, general raw, same, atTime, onTime⟩
  · -- The owed ring full at a cookie: `Untaken`, the arena written back.
    subst hr
    have bound := (TcpLayerCookie.overflow_untaken mem (owedLaw laws) hov).2.2
    have full : after.owed_len.val = ((owedLaw laws).view after.owed).length := by
      have := hci.owed_len_le; omega
    obtain ⟨relN, rowsN, nbN, dueN⟩ := TcpLayerTopInv.owed_writeback hview hshape prior rows nb due
    refine .inr ⟨full, s2, TcpLayerTakeGeneral.of_run mem (.kept stepAfter decode hsg keep
      (.cookie unmatched hov)), tcpTopRel_offered relN, ?_, ?_, reads, rowsN, nbN, dueN⟩
    · rw [hshape]
    · intro j; rw [hshape]

#print axioms after_tick_no_row_with

end TcpLayerTopRowsInvPlusArrive
