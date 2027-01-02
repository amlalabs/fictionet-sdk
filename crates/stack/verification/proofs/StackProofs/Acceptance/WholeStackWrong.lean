import StackProofs.Acceptance.FixedMemory
import StackProofs.Acceptance.WrongRuns
import StackProofs.Effect.SocketViewCalls
import StackProofs.Lemmas.VecTcpRows
import StackProofs.Top.Control.ReportsDue
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange

/-! # Wrong answers

Each is the stack that runs, but for the answers named here.

* `refusesEvery`: every call that can be refused is.
* `refusesGroups`: every group is refused, though the host is in none.
* `readsZeros`: on an open connection, a read gives as many zeros as the caller has room for.
* `readsNone`: a read that has room for octets answers that it read none, and not that it would wait.
* `tookNone`: a send of octets answers that it took none, and not that it would wait.
* `tookEverything`: a send answers that it took all the octets, whatever happened: here, after the
  program aborted the connection.
* `queuedEvery`: UDP answers `Ok` for every datagram: here, for one to port 0 on a bound socket.
* `closesEvery`: CLOSE answers that it closed the connection, though the program had aborted it.
* `alwaysNow`: the next poll is always needed now, though the last one, at this very time, left
  nothing: a program that waits as long as it is told polls for ever.
* `aMicroLater`: the same, one microsecond later each time.

`real_use` is a real use of the stack that runs: a connection over the loopback, whose
answers are the ones the statement ties to the records. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

def refusesEvery : ProgramCall → ProgramCall
  | .addresses asked _ => .addresses asked false
  | .routes asked _ => .routes asked false
  | .group change _ => .group change false
  | .reassemblyTimeout asked _ => .reassemblyTimeout asked false
  | .hardware address _ => .hardware address false
  | .tcpAdd buffers _ => .tcpAdd buffers (.Err ())
  | .tcpListen h at_ _ => .tcpListen h at_ (.Err .InvalidState)
  | .tcpConnect h remote from_ _ => .tcpConnect h remote from_ (.Err .InvalidState)
  | .tcpAccept listener _ _ => .tcpAccept listener (.Err .InvalidHandle) listener
  | .listenerOpen at_ backlog buffers options _ => .listenerOpen at_ backlog buffers options (.Err .Full)
  | .listenerClose gently listener _ => .listenerClose gently listener (.Err ())
  | .listenerOptions listener options _ _ => .listenerOptions listener options (.Err .InvalidHandle) listener
  | .tcpClose h _ => .tcpClose h .unknownHandle
  | .tcpAbort h _ => .tcpAbort h (.Err ())
  | .tcpRelease h _ => .tcpRelease h (.Err ())
  | .tcpRemove h _ => .tcpRemove h (.Err ())
  | .tcpOptions h options _ => .tcpOptions h options (.Err .InvalidHandle)
  | .tcpSend h data _ => .tcpSend h data (.Err .WouldBlock)
  | .tcpRoom h _ => .tcpRoom h (.Err .WouldBlock)
  | .tcpWritten h count _ => .tcpWritten h count (.Err .InvalidCount)
  | .tcpShown h most _ => .tcpShown h most (.Err .WouldBlock)
  | .tcpTaken h most _ => .tcpTaken h most (.Err .WouldBlock)
  | .tcpConsume h count _ => .tcpConsume h count (.Err .InvalidCount)
  | .tcpError h _ => .tcpError h (.Err ())
  | .tcpAbandoned h _ => .tcpAbandoned h (.Err ())
  | .udpAdd buffers _ => .udpAdd buffers (.Err ())
  | .udpBind h at_ _ => .udpBind h at_ (.Err .InUse)
  | .udpClose h _ => .udpClose h (.Err ())
  | .udpOptions h options _ => .udpOptions h options (.Err .InvalidHandle)
  | .udpSend h data to_ _ => .udpSend h data to_ (.Err .WouldBlock)
  | .udpRoom h len to_ _ => .udpRoom h len to_ (.Err .WouldBlock)
  | .udpWritten h _ => .udpWritten h (.Err .InvalidCount)
  | .udpRoomGivenUp h _ => .udpRoomGivenUp h (.Err ())
  | .udpShown h most _ => .udpShown h most (.Err .WouldBlock)
  | .udpOptionsShown h _ => .udpOptionsShown h (.Err .WouldBlock)
  | .udpTaken h most _ => .udpTaken h most (.Err .WouldBlock)
  | .udpError h _ => .udpError h (.Err ())
  | .udpPermission h on _ => .udpPermission h on false
  | call => call

def readsZeros : ProgramCall → ProgramCall
  | .tcpTaken h most _ => .tcpTaken h most (.Ok (List.replicate most 0#u8))
  | call => call

def readsNone : ProgramCall → ProgramCall
  | .tcpTaken h most _ => .tcpTaken h most (.Ok [])
  | call => call

def tookNone : ProgramCall → ProgramCall
  | .tcpSend h data _ => .tcpSend h data (.Ok 0#usize)
  | call => call

def tookEverything : ProgramCall → ProgramCall
  | .tcpSend h data answer =>
    .tcpSend h data (if fits : data.length ≤ Usize.max then .Ok (Slice.len (Slice.from data fits)) else answer)
  | call => call

def queuedEvery : ProgramCall → ProgramCall
  | .udpSend h data to_ _ => .udpSend h data to_ (.Ok ())
  | call => call

def closesEvery : ProgramCall → ProgramCall
  | .tcpClose h _ => .tcpClose h .closed
  | call => call

def alwaysNow : ProgramCall → ProgramCall
  | .wakeAt asked _ => .wakeAt asked (some asked)
  | call => call

def aMicroLater : ProgramCall → ProgramCall
  | .wakeAt asked _ => .wakeAt asked (some ⟨core.num.U64.wrapping_add asked.micros 1#u64⟩)
  | call => call

def refusesGroups : ProgramCall → ProgramCall
  | .group change _ => .group change false
  | call => call

private def someKey : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8

private theorem loopback_run (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    Runs 3#usize true sources ports ipv4Ids 1#u32 someKey 80#u16 1024#u16 hello hello :=
  tcp_loopback_rearmed_runs sources ports ipv4Ids 1#u32 someKey 80#u16 1024#u16 (by decide) (by decide) (by decide) hello hello
    (by decide) (by decide)

/-- A constructed network over the loopback. -/
private theorem some_start (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ∃ state : Net.State, Nonempty (PublicNetStart Net state) := by
  obtain ⟨_, _, start, _⟩ := loopback_run sources ports ipv4Ids
  exact ⟨_, ⟨start⟩⟩

/-- What the only call of a run told the program, when it knew nothing before. -/
private theorem told_first {o : Offsets} {s : Settings} {step : Step} (allowed : Allowed o s [step]) :
    ∃ (more : Records) (told : Program),
      Tells o s {} more { limit := s.receiveLimit, now := s.started } told step := by
  obtain ⟨_, _, replay⟩ := allowed
  obtain ⟨_, _, _, _, _, before, _, _, _, _, tells, _⟩ := Replay.last (steps := []) replay
  obtain ⟨rfl, rfl⟩ := replay_nil before
  exact ⟨_, _, tells⟩

/-- What a stack that answers as `say` must have on record after one call of a new network. -/
private theorem first_call {say : ProgramCall → ProgramCall} (meets : MeetsRfc (saying say)) {state next : Net.State}
    (start : PublicNetStart Net state) (call : PublicCall Net state next) {told_ : ProgramCall}
    (gives : say (shownBy call) = told_) :
    ∃ (o : Offsets) (s : Settings) (step : Step) (more : Records) (told : Program), MadeAsAsked o start s ∧
      TellsUser o s (Records.and {} more) step {} (userCalls more.tcpEvents) { limit := s.receiveLimit, now := s.started } told
        told_ ∧
      TellsUdp s (Records.and {} more) step.addressing (msOf step.now) step.denied (acceptedIn more.udpLog) (udpCalls (ordinaryIn more.udpLog))
        { limit := s.receiveLimit, now := s.started } told told_ ∧
      TellsMemory s more.tcpLog { limit := s.receiveLimit, now := s.started } told told_ := by
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, allowed⟩ := meets Net start (.cons call (.nil _))
  obtain ⟨step, more, rfl, ⟨real, is, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  obtain ⟨more, told, tells⟩ := told_first allowed
  have as_ : say real.call = told_ := (congrArg say is.said).trans gives
  have tcp := tells.1.1
  have udp := tells.1.2.1
  have memory := tells.2.1
  dsimp only at tcp udp memory
  rw [as_] at tcp udp memory
  exact ⟨o, s, _, more, told, made, tcp, udp, memory⟩

/-! ## Wrong answers on a new network -/

/-- The network has three places for a TCP socket and gave out none. -/
theorem refusesEvery_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying refusesEvery) := by
  intro meets
  obtain ⟨_, _, start, _, _, _, _, _, began, _⟩ := loopback_run sources ports ipv4Ids
  obtain ⟨answer, next, ran⟩ := public_net_calls_return start (.nil _) (.addTcp loopbackTcpBuffers) trivial
  obtain ⟨_, s, _, more, _, made, tcp, _, quiet⟩ := first_call meets start (.addTcp _ answer next ran)
    (told_ := .tcpAdd loopbackTcpBuffers (.Err ())) rfl
  obtain ⟨_, _, no⟩ := tcp
  obtain ⟨n, counted, places, enough⟩ := made.tcpPlaces
  rw [began.rows] at enough
  have made_ : start.tcpHost = start.tcpFresh := by
    have installed := start.installed
    rw [began.cookieKey] at installed
    exact installed
  have some_ : 0 < n.val := Nat.lt_of_lt_of_le (by decide) enough
  obtain ⟨i, row, read, receive, send, early⟩ := SameVec.rows_buffers start.tcpNew counted some_
  have room := began.room i row (made_ ▸ read)
  rcases made.no_place rfl (r := .and {} more) (quiet.none_fitted (made.keeps_memory rfl)) no with all | long
  · rcases all 0#u32 (some_.trans_eq places.symm) with (⟨_, has, _⟩ | ⟨_, has, _⟩ | many) | small
    · cases has
    · cases has
    · simp at many; scalar_tac
    · exact small ⟨(receive.trans room.receive).ge, (send.trans room.send).ge,
        fun _ asked => Option.some.inj asked ▸ (early.trans room.early).ge⟩
  · simp only [TcpMisfit, loopbackTcpBuffers] at long
    scalar_tac

section Count

variable {o : Offsets} {s : Settings} {r : Records} {step : Step} {calls : List UserCall} {g g' : Program} {h : sockets.TcpHandle}

/-- Whatever has come, a read with room does not answer that it read none. -/
theorem read_none {most : Nat} (room : most ≠ 0) : ¬ TellsTcp o s r step calls g g' (.tcpTaken h most (.Ok [])) :=
  fun ⟨_, _, _, _, _, empty, _⟩ => room (empty rfl).1

/-- Whatever the buffer holds, a full one included, a send of octets does not answer that it took none. -/
theorem took_none {data : List U8} (some_ : data ≠ []) : ¬ TellsTcp o s r step calls g g' (.tcpSend h data (.Ok 0#usize)) :=
  fun ⟨_, _, _, count, _⟩ =>
    count.elim (fun all => some_ (List.length_eq_zero_iff.mp all.symm)) fun part => absurd part.1 (by simp)

/-- While nothing has come, a read without room answers that it would wait, like every other read. -/
theorem waits_without_room {nm : fictionet_interface_streams.tcp.TcpName} (named : g.nm h = some nm) (none_ : NoneYet o s r g h nm) :
    TellsTcp o s r step [] g g (.tcpTaken h 0 (.Err .WouldBlock)) :=
  ⟨by simp [Refusals], rfl, .none_ nm named none_⟩

end Count

theorem readsNone_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying readsNone) := by
  intro meets
  obtain ⟨_, _, start, run, _⟩ := loopback_run sources ports ipv4Ids
  obtain ⟨answer, next, filled, ran⟩ := public_net_calls_return start (.nil _) (.tcpRecvSlice run.server run.mintedServer hello) trivial
  obtain ⟨_, _, step, _, _, _, tcp, _⟩ := first_call meets start (.tcpRecvSlice run.server run.mintedServer hello answer next filled ran) rfl
  exact read_none (step := step) (by decide) tcp

theorem tookNone_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying tookNone) := by
  intro meets
  obtain ⟨_, _, start, run, _⟩ := loopback_run sources ports ipv4Ids
  obtain ⟨answer, next, ran⟩ := public_net_calls_return start (.nil _) (.tcpSendSlice run.server run.mintedServer hello) trivial
  obtain ⟨_, _, step, _, _, _, tcp, _⟩ := first_call meets start (.tcpSendSlice run.server run.mintedServer hello answer next ran) rfl
  exact took_none (step := step) (by decide) tcp

theorem hello_fits : hello.val.length ≤ Usize.max := by scalar_tac

/-- 224.1.1.1 is a group like any other, and the host is in none. -/
theorem refusesGroups_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying refusesGroups) := by
  intro meets
  obtain ⟨_, ⟨start⟩⟩ := some_start sources ports ipv4Ids
  obtain ⟨answer, next, ran⟩ := public_net_calls_return start (.nil _) (.joinGroup4 3758162177#u32) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, _, all, _, _, replay⟩ := meets Net start (.cons (.joinGroup4 _ answer next ran) (.nil _))
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  obtain ⟨_, _, _, _, _, before, _, _, _, shown, _, _⟩ := Replay.last (steps := []) replay
  obtain ⟨rfl, rfl⟩ := replay_nil before
  have called : refusesGroups a.call = .group (.join4 3758162177#u32) false := congrArg refusesGroups isA.said
  rcases (shown.settings.joined _ _ called).2.mp rfl with no | ⟨-, many | ⟨_, run, -, many⟩⟩
  · exact no (by unfold JoinsAndLeaves; decide)
  · simp at many
  · rw [run.due] at many
    exact absurd (show 16 ≤ 0 from many) (by decide)

/-! ## Wrong answers on an opened connection -/

/-- No reset is owed on an empty record: `OwesReset` is no reason that always holds. -/
theorem owes_no_reset : ¬ OwesReset {} := by
  rintro ⟨st, is, no⟩
  exact no (Option.some.inj is).symm

/-- The stack that runs, with an OPEN that succeeds and then the answers `say`. -/
def answering (say : ProgramCall → ProgramCall) : Step → Step := fun step => { step with call := say (obliging step.call) }

theorem answering_obliges {say : ProgramCall → ProgramCall} (addresses : ∀ asked, say (.addresses asked true) = .addresses asked true)
    (add : ∀ buffers answer, say (.tcpAdd buffers answer) = .tcpAdd buffers answer)
    (connect : ∀ h remote from_, say (.tcpConnect h remote from_ (.Ok ())) = .tcpConnect h remote from_ (.Ok ())) :
    Obliges (answering say) where
  addresses is := by simp only [answering]; rw [is]; exact addresses _
  add is := by simp only [answering]; rw [is]; exact add _ _
  connect is := by simp only [answering]; rw [is]; exact connect _ _ _
  still _ still_ := still_

private theorem took_all {h : sockets.TcpHandle} {answer} : ∃ n,
    tookEverything (.tcpSend h hello.val answer) = .tcpSend h hello.val (.Ok n) :=
  ⟨(Slice.from hello.val hello_fits).len, by simp only [tookEverything, hello_fits, ↓reduceDIte]⟩

/-- The program dialled and aborted the connection, so no send can take anything. -/
theorem tookEverything_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answering tookEverything)) := by
  intro meets
  obtain ⟨_, _, start, h, minted, dial, _, _, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide) fromHere_named
  obtain ⟨gone, next₁, ran₁⟩ := public_net_calls_return start dial (.abortTcp h minted) trivial
  obtain ⟨sent, next₂, ran₂⟩ :=
    public_net_calls_return start (join dial (.cons (.abortTcp h minted gone next₁ ran₁) (.nil _))) (.tcpSendSlice h minted hello) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start
    (join dial (.cons (.abortTcp h minted gone next₁ ran₁) (.cons (.tcpSendSlice h minted hello sent next₂ ran₂) (.nil _))))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨b, isB, rfl⟩, all₂⟩ := steps_cons all₁
  obtain rfl := steps_nil all₂
  rw [List.append_cons] at replay
  obtain ⟨_, _, known⟩ := reads (answering_obliges (say := tookEverything) (fun _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl) made
  obtain ⟨g₁, _, _, _, _, before, _, _, _, _, tellsB, _⟩ := Replay.last replay
  obtain ⟨g₀, _, _, told, _, before₀, _, rfl, _, _, tellsA, _⟩ := Replay.last before
  have callA : tookEverything (obliging a.call) = .tcpAbort h gone := congrArg (tookEverything ∘ obliging) isA.said
  obtain ⟨n, took⟩ := took_all (h := h) (answer := sent)
  have callB : tookEverything (obliging b.call) = .tcpSend h hello.val (.Ok n) :=
    (congrArg (tookEverything ∘ obliging) isB.said).trans took
  have tcpA := tellsA.1.1
  have tcpB := tellsB.1.1
  simp only [answering] at tcpA tcpB
  rw [callA] at tcpA
  rw [callB] at tcpB
  obtain ⟨-, d, k⟩ := known early before₀
  cases gone with
  | Err _ => exact tcpA.1 k.has
  | Ok _ =>
    have aborted : told.over h = some .aborted := by rw [tcpA.2.2]; simp [Program.ending, put]
    obtain ⟨_, _, _, device⟩ := isA.device
    exact Option.some_ne_none _
      (((congrFun (after_over (step := answering tookEverything a) device.1) h).trans aborted).symm.trans tcpB.1)

/-- The program dialled and aborted the connection, so there is none to close. -/
theorem closesEvery_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answering closesEvery)) := by
  intro meets
  obtain ⟨_, _, start, h, minted, dial, _, _, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide) fromHere_named
  obtain ⟨gone, next₁, ran₁⟩ := public_net_calls_return start dial (.abortTcp h minted) trivial
  obtain ⟨closed_, next₂, ran₂⟩ :=
    public_net_calls_return start (join dial (.cons (.abortTcp h minted gone next₁ ran₁) (.nil _))) (.closeTcp h minted) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start
    (join dial (.cons (.abortTcp h minted gone next₁ ran₁) (.cons (.closeTcp h minted closed_ next₂ ran₂) (.nil _))))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨b, isB, rfl⟩, all₂⟩ := steps_cons all₁
  obtain rfl := steps_nil all₂
  rw [List.append_cons] at replay
  obtain ⟨_, _, known⟩ := reads (answering_obliges (say := closesEvery) (fun _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl) made
  obtain ⟨g₁, _, _, _, _, before, _, _, _, _, tellsB, _⟩ := Replay.last replay
  obtain ⟨g₀, _, _, told, _, before₀, _, rfl, _, _, tellsA, _⟩ := Replay.last before
  obtain ⟨-, d, k⟩ := known early before₀
  have callA : closesEvery (obliging a.call) = .tcpAbort h gone := congrArg (closesEvery ∘ obliging) isA.said
  have callB : closesEvery (obliging b.call) = .tcpClose h .closed := congrArg (closesEvery ∘ obliging) isB.said
  have tcpA := tellsA.1.1
  have tcpB := tellsB.1.1
  simp only [answering] at tcpA tcpB
  rw [callA] at tcpA
  rw [callB] at tcpB
  cases gone with
  | Err _ => exact tcpA.1 k.has
  | Ok _ =>
    have aborted : told.over h = some .aborted := by rw [tcpA.2.2]; simp [Program.ending, put]
    obtain ⟨_, _, _, device⟩ := isA.device
    obtain ⟨_, _, notAborted, _⟩ := tcpB
    exact notAborted ((congrFun (after_over (step := answering closesEvery a) device.1) h).trans aborted)

/-- No datagram goes to port 0. -/
theorem queuedEvery_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying queuedEvery) := by
  intro meets
  obtain ⟨i, ss, start, e, _⟩ := owned_loopback_exchange_runs sources ports ipv4Ids ⟨0#u64⟩ 1#u32 someKey someKey 7#u16 9#u16 (by decide)
    (by decide) (by decide) hello hello (by decide) (by decide)
  let bound := e.setUp (.nil _)
  obtain ⟨answer, next, ran⟩ := public_net_calls_return start bound (.udpSendSlice e.handleA e.mintedA hello ⟨ended 0#u16, none⟩) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, _, all, _, _, replay⟩ := meets _ start
    (join bound (.cons (.udpSendSlice e.handleA e.mintedA hello ⟨ended 0#u16, none⟩ answer next ran) (.nil _)))
  obtain ⟨x, _, rfl, _, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  obtain ⟨_, _, _, _, _, _, _, _, _, _, tells, _⟩ := Replay.last replay
  have udp := tells.1.2.1
  dsimp only at udp
  rw [show queuedEvery a.call = .udpSend e.handleA hello.val ⟨ended 0#u16, none⟩ (.Ok ()) from congrArg queuedEvery isA.said] at udp
  obtain ⟨_, _, _, _, queued⟩ := udp
  exact queued.remote.2.1 rfl

/-- The program dialled and polled at 0, and the device took all. It asks at 0 when to poll next, and
hears a time in the same millisecond. -/
private theorem soon_refuted {say : ProgramCall → ProgramCall} {soon : fictionet_core.Time} (same : msOf soon.micros.val = 0)
    (wakes : ∀ due, say (.wakeAt ⟨0#u64⟩ due) = .wakeAt ⟨0#u64⟩ (some soon)) (poll : ∀ t said, say (.poll t said) = .poll t said)
    (obliges : Obliges (answering say)) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answering say)) := by
  intro meets
  obtain ⟨_, _, start, h, minted, dial, dev, _, reads⟩ := dial_run sources ports ipv4Ids silent idle fromHere (by decide)
      fromHere_named
  obtain ⟨said, next₁, ran₁⟩ := peer_poll_returns start dial ⟨0#u64⟩
  obtain ⟨due, ran₂⟩ :=
    public_net_calls_return start (join dial (.cons (.poll ⟨0#u64⟩ said next₁ ran₁) (.nil _))) (.pollAt ⟨0#u64⟩) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, g, r, replay⟩ := meets _ start
    (join dial (.cons (.poll ⟨0#u64⟩ said next₁ ran₁) (.cons (.pollAt ⟨0#u64⟩ due ran₂) (.nil _))))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨b, isB, rfl⟩, all₂⟩ := steps_cons all₁
  obtain rfl := steps_nil all₂
  rw [List.append_cons] at replay
  obtain ⟨bare, _, known⟩ := reads obliges made
  obtain ⟨called, read, refused, _⟩ := peer_poll isA
  obtain ⟨g₁, r₁, more, _, _, before, _, _, _, shown, _, _⟩ := Replay.last replay
  have callA : (answering say a).call = .poll ⟨0#u64⟩ said := by simp only [answering]; rw [called]; exact poll _ _
  have callB : (answering say b).call = .wakeAt ⟨0#u64⟩ (some soon) := (congrArg (say ∘ obliging) isB.said).trans (wakes _)
  obtain ⟨g₀, _, moreA, _, before₀, rfl, now, _, _, rfl⟩ := polled before callA
  obtain ⟨outward, d, k⟩ := known early before₀
  have now₁ : (answering say a).now = 0 := by rw [now, k.fresh.now]; rfl
  have clock := shown.clock
  unfold Clocked at clock
  rw [callB] at clock
  have now₂ : (answering say b).now = 0 := clock.trans now₁
  have due_ := shown.polled
  unfold PollSays at due_
  rw [callB, now₂] at due_
  have few := not_full (before.none_sent_inside bare.plain (List.forall_mem_append.mpr
    ⟨outward, List.forall_mem_singleton.mpr (.quiet callA (read.trans (by rw [dev]; rfl)))⟩))
  have settled : ∀ r n, (Program.after o s g₀ (answering say a) r moreA n).settledAt = some 0 := by
    intro r n
    simp only [Program.after, callA]
    rw [ite_eq_left ⟨refused, few⟩, now₁]
  have later := due_.later 0 (settled _ _) rfl (by simp [msOf, countsFrom, U64.max_eq]) soon.micros.val rfl
  rw [same] at later
  exact Nat.not_lt_zero _ later

theorem alwaysNow_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answering alwaysNow)) :=
  soon_refuted (soon := ⟨0#u64⟩) (by decide) (fun _ => rfl) (fun _ _ => rfl)
    (answering_obliges (fun _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl) sources ports ipv4Ids

theorem aMicroLater_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (answering aMicroLater)) :=
  soon_refuted (soon := ⟨core.num.U64.wrapping_add 0#u64 1#u64⟩) (by decide) (fun _ => rfl) (fun _ _ => rfl)
    (answering_obliges (fun _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl) sources ports ipv4Ids

/-! ## A stack that lies on an open connection -/

/-- The server has the client's six octets before it and takes them: it gets six zeros. -/
theorem readsZeros_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (saying readsZeros) := by
  intro meets
  obtain ⟨_, _, start, run, _, _, rearm, e, _, _, _, facts, _⟩ := loopback_run sources ports ipv4Ids
  let opened : PublicTrace Net _ ⟨e.iface2, ⟨[e.seen], none⟩, e.s₂⟩ := join run.calls <| join (rearm.calls _) <|
    .cons (.setTcpOptions run.server e.mintedServer ackAtOnce (.Ok ()) e.setServer
      (StackEffect.tcp_view_set_options _ ▸ e.serverOptions)) <|
    .cons (.setTcpOptions run.client e.mintedClient ackAtOnce (.Ok ()) e.setClient
      (StackEffect.tcp_view_set_options _ ▸ e.clientOptions)) <|
    .cons (.tcpSendSlice run.client e.mintedClient hello (.Ok e.count) e.queued
      (StackEffect.tcp_view_send_slice _ ▸ e.send)) <|
    .cons (.poll ⟨0#u64⟩ .SocketStateChanged ⟨e.iface1, ⟨[e.sent], none⟩, e.s₁⟩ e.poll₁) <|
    .cons (.poll ⟨0#u64⟩ .SocketStateChanged ⟨e.iface2, ⟨[e.seen], none⟩, e.s₂⟩ e.poll₂) <| .nil _
  obtain ⟨answer, next, filled, ran⟩ :=
    public_net_calls_return start (join opened <|
      .cons (.tcpPeekSlice run.server e.mintedServer hello (.Ok e.count) e.shown e.peeked
        (StackEffect.tcp_view_peek_slice _ ▸ e.peek)) <| .nil _)
      (.tcpRecvSlice run.server run.mintedServer hello) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, _, all, g, r, replay⟩ := meets Net start (join opened <|
    .cons (.tcpPeekSlice run.server e.mintedServer hello (.Ok e.count) e.shown e.peeked
      (StackEffect.tcp_view_peek_slice _ ▸ e.peek)) <|
    .cons (.tcpRecvSlice run.server run.mintedServer hello answer next filled ran) <| .nil _)
  obtain ⟨early, _, rfl, _, all₁⟩ := steps_join opened _ all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, all₂⟩ := steps_cons all₁
  obtain ⟨_, _, rfl, ⟨b, isB, rfl⟩, all₃⟩ := steps_cons all₂
  obtain rfl := steps_nil all₃
  rw [List.append_cons] at replay
  obtain ⟨g₂, _, _, told₂, _, before, _, _, _, _, tells₂, _⟩ := Replay.last replay
  obtain ⟨g₁, _, _, told₁, _, _, _, rfl, _, _, tells₁, _⟩ := Replay.last before
  have six : e.peeked.val.take e.count.val = hello.val := by rw [facts.peeked, facts.count]; exact List.take_left' rfl
  have callA : readsZeros a.call = .tcpShown run.server hello.length (.Ok hello.val) :=
    (congrArg readsZeros isA.said).trans (congrArg (ProgramCall.tcpShown _ _ <| .Ok ·) six)
  have callB : readsZeros b.call = .tcpTaken run.server hello.length (.Ok (List.replicate hello.length 0#u8)) :=
    congrArg readsZeros isB.said
  have tcp₁ := tells₁.1.1
  have tcp₂ := tells₂.1.1
  dsimp only at tcp₁ tcp₂
  rw [callA] at tcp₁
  rw [callB] at tcp₂
  obtain ⟨_, _, nm, _, agree, _, now⟩ := tcp₁
  obtain ⟨_, _, _, zeros, _⟩ := tcp₂
  have first : (told₁.shown run.server).head? = some 104#u8 := by
    rw [now]
    simp only [put, ite_true]
    split
    · rcases agree with ⟨_, h⟩ | h
      · rw [← h]; simp [hello]
      · rw [h.eq_of_length_le (by assumption)]; simp [hello]
    · simp [hello]
  obtain ⟨_, _, _, device⟩ := isA.device
  replace zeros : Agree _ (told₁.shown run.server) :=
    congrFun (after_shown (step := { a with call := readsZeros a.call }) device.1) run.server ▸ zeros
  cases is : told₁.shown run.server with
  | nil => rw [is] at first; cases first
  | cons x xs =>
    rw [is] at first zeros
    obtain rfl : x = 104#u8 := by simpa using first
    have long : hello.length = 6 := by simp [hello, Slice.length]
    rw [long] at zeros
    rcases zeros with h | h <;> simp [List.replicate, List.cons_prefix_cons] at h

/-! ## A real use -/

/-- What a program sees of a sequence of calls. -/
def shownIn {p : PublicProfile} : {before after : p.State} → PublicTrace p before after → List ProgramCall
  | _, _, .nil _ => []
  | _, _, .cons call rest => shownBy call :: shownIn rest

theorem shownIn_join {p : PublicProfile} {a b c : p.State} (first : PublicTrace p a b) (next : PublicTrace p b c) :
    shownIn (join first next) = shownIn first ++ shownIn next := by
  induction first with
  | nil _ => rfl
  | cons call rest ih => exact congrArg (shownBy call :: ·) (ih next)

/-- The premises are met by a real use: on a constructed network a program listens and
connects over the loopback, sends six octets, and reads the same six at the far end. -/
theorem real_use (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ∃ (initial final : Net.State) (_ : PublicNetStart Net initial) (calls : PublicTrace Net initial final)
      (server client : sockets.TcpHandle) (six : Usize), six.val = 6 ∧
      .tcpListen server ⟨none, 80#u16⟩ (.Ok ()) ∈ shownIn calls ∧
      .tcpConnect client (ended 80#u16) ⟨some (.V4 home), 1024#u16⟩ (.Ok ()) ∈ shownIn calls ∧
      .tcpSend client hello.val (.Ok six) ∈ shownIn calls ∧
      .tcpShown server 6 (.Ok hello.val) ∈ shownIn calls ∧
      .tcpConsume server six (.Ok ()) ∈ shownIn calls ∧
      .tcpTaken client 6 (.Ok hello.val) ∈ shownIn calls := by
  obtain ⟨_, _, start, o, _, _, rearm, e, _, _, _, facts, _⟩ := loopback_run sources ports ipv4Ids
  have shown : e.peeked.val.take e.count.val = hello.val := by rw [facts.peeked, facts.count]; exact List.take_left' rfl
  have taken : e.filled.val.take e.count.val = hello.val := by rw [facts.filled, facts.count]; exact List.take_left' rfl
  have long : hello.length = 6 := by simp [hello, Slice.length]
  refine ⟨_, _, start, join o.calls (join (rearm.calls _) e.calls), o.server, o.client, e.count, facts.count, ?_⟩
  simp only [shownIn_join, List.mem_append]
  refine ⟨.inl ?_, .inl ?_, .inr (.inr ?_), .inr (.inr ?_), .inr (.inr ?_), .inr (.inr ?_)⟩ <;>
    simp [Opening.calls, Echo.calls, shownIn, shownBy, octetsRead, shown, taken, long]

end

end StackAccept

#print axioms StackAccept.refusesEvery_refuted
#print axioms StackAccept.readsZeros_refuted
#print axioms StackAccept.waits_without_room
#print axioms StackAccept.readsNone_refuted
#print axioms StackAccept.tookNone_refuted
#print axioms StackAccept.tookEverything_refuted
#print axioms StackAccept.queuedEvery_refuted
#print axioms StackAccept.closesEvery_refuted
#print axioms StackAccept.real_use
#print axioms StackAccept.refusesGroups_refuted
#print axioms StackAccept.alwaysNow_refuted
#print axioms StackAccept.aMicroLater_refuted
