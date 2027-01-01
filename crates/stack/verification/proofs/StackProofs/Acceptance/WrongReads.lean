import StackProofs.Acceptance.WrongFrames
import StackProofs.Acceptance.WholeStackWrong

/-! # Stacks that hide what the peer sent

The program dials and polls; the peer answers the SYN, and the next poll reads the answer.

* `ignoresReset`: the peer resets the connection, and a SEND still says that it took the octets.
* `dropsData`: the peer accepts and sends four octets, and a RECEIVE says that there are none yet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-- The stack that runs, with the answers `say`. The window of its SYN is 8192 octets, as it is. -/
def replying (say : ProgramCall → ProgramCall) (step : Step) : Step :=
  { step with call := say (obliging step.call), wrote := step.wrote.map with8192 }

open Classical in
/-- A peer that answers a SYN of the connection. -/
def onSyn (reply : Nat → List (Slice U8)) (frame : List U8) : List (Slice U8) :=
  if Shaped frame ∧ CarriesSyn .Ip frame flow (seqOf frame) then reply (seqOf frame) else []

/-- The calls up to the poll that read the answer are said as they are. -/
structure Plain (say : ProgramCall → ProgramCall) : Prop where
  addresses : ∀ asked, say (.addresses asked true) = .addresses asked true
  add : ∀ buffers answer, say (.tcpAdd buffers answer) = .tcpAdd buffers answer
  connect : ∀ h remote from_, say (.tcpConnect h remote from_ (.Ok ())) = .tcpConnect h remote from_ (.Ok ())
  poll : ∀ t answer, say (.poll t answer) = .poll t answer

theorem Plain.obliges {say : ProgramCall → ProgramCall} (plain : Plain say) : Obliges (replying say) where
  addresses is := by simp only [replying]; rw [is]; exact plain.addresses _
  add is := by simp only [replying]; rw [is]; exact plain.add _ _
  connect is := by simp only [replying]; rw [is]; exact plain.connect _ _ _
  still _ still_ := ⟨still_.1, by show List.map _ _ = []; rw [still_.2]; rfl⟩

/-- What is known when the answer to the SYN `seq` was read in `step`, by a program that knew `g`. -/
structure Read (s : Settings) (reply : Nat → List (Slice U8)) (h : sockets.TcpHandle) (g : Program) (step : Step) (d : Dial)
    (seq : Nat) : Prop where
  has : d ∈ g.dials ∧ d.handle = h
  flows : d.toFlow = flow
  bare : s.medium = .Ip
  takes : TakesFrom step.addressing d
  got : g.got.drop d.got = []
  under : g.under.drop d.got = []
  syn : SynOf s.medium g d 0 seq 8192
  read : step.read = (reply seq).map (·.val)
  room : min g.limit.val s.mtu.val = 1500

/-- The program dials and polls twice, and reads the answer. No packet of the other end went inside the host. -/
theorem answered {say : ProgramCall → ProgramCall} (plain : Plain say) (reply : Nat → List (Slice U8))
    (some_ : ∀ seq, reply seq ≠ [])
    (away : ∀ seq, ∀ f ∈ reply seq, octet f.val 0 / 16 = 4 ∧ (f.val.drop 12).take 4 ≠ [192#u8, 0#u8, 2#u8, 1#u8])
        (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ∃ (initial middle : (PeerNet bareIp (onSyn reply)).State) (start : PublicNetStart _ initial) (h : sockets.TcpHandle)
      (_ : h.tag ≠ 0#u64) (calls : PublicTrace _ initial middle),
      ∀ {o s}, MadeAsAsked o start s → ∀ {x g r}, StepsOf (changed (replying say) _) calls x → Replay o s x g r →
        ∃ g₁ step r more n d seq, g = g₁.after o s step r more n ∧ Read s reply h g₁ step d seq ∧
          ¬ WentInside s r d (ComesBack · d.toFlow) := by
  obtain ⟨_, middle, start, h, minted, dial, dev, long, reads⟩ :=
    dial_run sources ports ipv4Ids (onSyn reply) idle fromHere (by decide) fromHere_named
  obtain ⟨said₁, next₁, ran₁⟩ := peer_poll_returns start dial ⟨0#u64⟩
  obtain ⟨said₂, next₂, ran₂⟩ := peer_poll_returns start (join dial (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁) (.nil _))) ⟨1000#u64⟩
  refine ⟨_, _, start, h, minted,
    join dial (.cons (.poll ⟨0#u64⟩ said₁ next₁ ran₁) (.cons (.poll ⟨1000#u64⟩ said₂ next₂ ran₂) (.nil _))), ?_⟩
  intro o s made x g r all replay
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨p, isP, rfl⟩, all₁⟩ := steps_cons all
  obtain ⟨_, _, rfl, ⟨q, isQ, rfl⟩, all₂⟩ := steps_cons all₁
  obtain rfl := steps_nil all₂
  rw [List.append_cons] at replay
  obtain ⟨bare, _, known⟩ := reads plain.obliges made
  obtain ⟨callP, readP, refusedP, devP⟩ := peer_poll isP
  obtain ⟨callQ, readQ, _, _⟩ := peer_poll isQ
  have quiet : p.read = [] := by rw [readP, dev]; rfl
  have callQ : (replying say q).call = .poll ⟨1000#u64⟩ said₂ := by simp only [replying]; rw [callQ]; exact plain.poll _ _
  obtain ⟨g₁, r₁, more₂, n₂, before, rfl, _, heldQ, _, _⟩ := polled replay callQ
  have callP : (replying say p).call = .poll ⟨0#u64⟩ said₁ := by simp only [replying]; rw [callP]; exact plain.poll _ _
  obtain ⟨g₀, r₀, more₁, n₁, before₀, rfl, now, held, does, rfl⟩ := polled before callP
  obtain ⟨outward, d, k⟩ := known early before₀
  have now : p.now = 0 := by rw [show p.now = _ from now, k.fresh.now]; rfl
  have w := k.waiting.next (o := o) (s := s) (step := replying say p) (r := r₀.and more₁) (more := more₁) (n := n₁) quiet held
  have flows : d.toFlow = flow := by
    rw [show d.toFlow = ⟨d.source, d.port, d.remote⟩ from rfl, k.asked here rfl, k.port (by decide), k.remote]
  have refused : (replying say p).refused = [] := refusedP
  -- The SYN went, so the peer had one to answer.
  obtain ⟨few, back, inside, -⟩ := w.outside before bare.plain
    (List.forall_mem_append.mpr ⟨outward, List.forall_mem_singleton.mpr (.quiet callP quiet)⟩)
  obtain ⟨seq, gone, -⟩ := (does.left.syns d (by rw [w.dials]; exact List.mem_singleton.mpr rfl)).1.resolve_right
    (w.no_excuse bare rfl (not_or.mpr ⟨absurd refused, few⟩) back (by show p.now < _; rw [now, k.now]; decide))
  obtain ⟨_, _, frame, went, syn, _⟩ := gone.resolve_right (inside seq)
  have went := List.mem_of_mem_drop went
  change _ ∈ g₀.sent ++ (p.wrote.map with8192).map (p.now, ·) at went
  rw [k.fresh.sent, List.nil_append] at went
  obtain ⟨_, mem, eq⟩ := List.mem_map.mp went
  cases eq
  obtain ⟨real, wrote, rfl⟩ := List.mem_map.mp mem
  rw [bare.medium, flows] at syn
  have shaped := with8192_shaped syn
  have syn := (with8192_syn shaped seq).mp syn
  have own : ∀ {f seq}, CarriesSyn .Ip f flow seq → seqOf f = seq := fun is => is.2.2.2.2
  have run := replay
  obtain ⟨f, wrote, has, queue⟩ := tookAll_first (answer := onSyn reply) { middle.dev with queue := [] } (by rw [dev])
    p.wrote ⟨real, wrote, by unfold onSyn; rw [ite_eq_left ⟨shaped, by rw [own syn]; exact syn⟩]; exact some_ _⟩
  unfold onSyn at has
  split at has
  · rename_i good
    have answer : q.read = (reply (seqOf f)).map (·.val) := by
      rw [readQ, devP, queue]
      unfold onSyn
      rw [ite_eq_left good]; rfl
    refine ⟨_, replying say q, _, more₂, n₂, d, seqOf f, rfl, ⟨⟨by rw [w.dials]; exact List.mem_singleton.mpr rfl, k.handle⟩,
      flows, bare.medium, takes_from_there (heldQ.trans w.addrs) k.remote k.source4 k.source, ?_, ?_, ?_, answer, ?_⟩, ?_⟩
    · exact List.drop_eq_nil_of_le (Nat.le_of_eq w.got)
    · show (g₀.under ++ p.read.map _).drop d.got = []; rw [k.fresh.under, quiet]; exact List.drop_nil
    · refine ⟨with8192 f, ?_, by rw [bare.medium, flows]; exact (with8192_syn good.1 _).mpr good.2, ?_⟩
      · rw [k.sent, List.drop_zero]
        show _ ∈ g₀.sent ++ (p.wrote.map with8192).map (p.now, ·)
        rw [k.fresh.sent, now]
        exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨f, wrote, rfl⟩, rfl⟩
      · rw [bare.medium, k.remote]; exact (with8192_window good.1).symm
    · have limit : (g₀.after o s (replying say p) (r₀.and more₁) more₁ n₁).limit = g₀.limit := by
        simp only [Program.after, callP]
      rw [limit, k.limit, made_mtu made long bare.medium]; decide
    · refine (run.none_went_inside bare.plain (List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨outward,
        List.forall_mem_singleton.mpr (.quiet callP quiet)⟩, List.forall_mem_singleton.mpr
          ⟨by rw [callQ]; trivial, fun frame read => ?_⟩⟩) (by rw [k.remote]; rfl)).1
      rw [show (replying say q).read = _ from answer] at read
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp read
      rw [bare.medium]
      exact ⟨trivial, away _ x inside⟩
  · exact absurd rfl has

def octetsOut (list : List U8) (short : list.length ≤ 44) : Slice U8 := Slice.from list (by scalar_tac)

/-! ## A reset -/

def withReset (seq : Nat) : List (Slice U8) := [octetsOut (resets seq) (by rw [resets_length]; decide)]

/-- What comes from the peer is an IPv4 packet with another source than 192.0.2.1. -/
theorem fromPeer_away (seq ack : Nat) (flags : U8) (data : List U8) : octet (fromPeer seq ack flags data) 0 / 16 = 4 ∧
    ((fromPeer seq ack flags data).drop 12).take 4 ≠ [192#u8, 0#u8, 2#u8, 1#u8] := by
  constructor <;> simp [fromPeer, ipHead, two, bothEnds, octet]

/-- After the poll that read the reset, the program knows that the connection is over, when no SYN of the peer came inside the
host. -/
theorem Read.reset {o : Offsets} {s : Settings} {h : sockets.TcpHandle} {g : Program} {step : Step} {d : Dial} {seq n : Nat}
    {r more : Records}
    (k : Read s withReset h g step d seq) (noSyn : ¬ WentInside s r d fun packet => ComesBack packet d.toFlow ∧
      octet (segmentIn (isV6 d.remote.address) packet) 13 / 2 % 2 = 1) : (g.after o s step r more n).over h = some .reset := by
  have came : ∃ d ∈ g.dials, d.handle = h ∧ ResetCame s g step r d :=
    ⟨d, k.has.1, k.has.2, k.bare, k.takes, k.got, 0, seq, 8192, resets seq, [], k.syn, by
      rw [k.read]; simp [withReset, octetsOut], by rw [k.room, resets_length]; decide, by rw [k.flows]; exact resets_syn seq,
      fun ⟨_, e, _, _, is, sends, _⟩ => noSyn ⟨e, by rw [is]; simp, sends⟩⟩
  simp only [Program.after]
  exact ite_eq_left came

theorem ignoresReset_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (replying tookEverything)) := by
  intro meets
  have plain : Plain tookEverything := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_, _, start, h, minted, calls, reads⟩ := answered plain withReset (fun _ => by simp [withReset])
    (fun _ f inside => by rw [List.mem_singleton.mp inside]; exact fromPeer_away ..) sources ports ipv4Ids
  obtain ⟨sent, next, ran⟩ := public_net_calls_return start calls (.tcpSendSlice h minted hello) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, _, _, replay⟩ :=
    meets _ start (join calls (.cons (.tcpSendSlice h minted hello sent next ran) (.nil _)))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  obtain ⟨g, _, _, _, _, before, _, _, _, _, tells, _⟩ := Replay.last replay
  obtain ⟨g₁, step, r₁, more₁, n₁, d, seq, rfl, k, outside⟩ := reads made early before
  have call : tookEverything (obliging a.call) = .tcpSend h hello.val (.Ok (Slice.from hello.val hello_fits).len) :=
    (congrArg (tookEverything ∘ obliging) isA.said).trans (by
      show tookEverything (.tcpSend h hello.val sent) = _
      simp only [tookEverything, hello_fits, ↓reduceDIte])
  have tcp := tells.1.1
  simp only [replying] at tcp
  rw [call] at tcp
  have none_ := tcp.1
  rw [k.reset fun ⟨e, inside, now, ev, taken, f, packet, is, late, down, wire, back, _⟩ =>
    outside ⟨e, inside, now, ev, taken, f, packet, is, late, down, wire, back⟩] at none_
  cases none_

/-! ## Data -/

def withData (seq : Nat) : List (Slice U8) :=
  [octetsOut (accepts seq) (by rw [accepts_length]; decide), octetsOut (first seq) (by rw [first_length])]

/-- After the poll that read the data, the program was shown the four octets. -/
theorem Read.shown {o : Offsets} {s : Settings} {h : sockets.TcpHandle} {g : Program} {step : Step} {d : Dial} {seq n : Nat}
    {r more : Records} (k : Read s withData h g step d seq)
    (outside : ¬ WentInside s r d (ComesBack · d.toFlow)) : (g.after o s step r more n).shown h = four_ := by
  have read : step.read = [accepts seq, first seq] := by rw [k.read]; simp [withData, octetsOut]
  have came : ∃ d ∈ g.dials, d.handle = h ∧ OctetsCame s g step r d :=
    ⟨d, k.has.1, k.has.2, k.bare, by rw [read]; simp, outside, 0, seq, 8192, 5000, accepts seq, first seq, by
      rw [k.got, read]; rfl, ⟨(g.limit, step.addressing, g.sent.length), by rw [k.under, read]; rfl, by
        rw [List.take_length]; exact k.syn⟩, by
      rw [k.under, read]
      refine List.forall_mem_cons.mpr ⟨⟨?_, k.takes⟩,
        List.forall_mem_cons.mpr ⟨⟨?_, k.takes⟩, fun _ no => absurd no List.not_mem_nil⟩⟩
      · show (accepts seq).length ≤ _; rw [k.room, accepts_length]; decide
      · show (first seq).length ≤ _; rw [k.room, first_length]; decide,
      by rw [k.flows]; exact accepts_syn seq, by rw [k.flows]; exact first_octets seq⟩
  simp only [Program.after]
  rw [ite_eq_left came, read]
  exact first_data seq

/-- A RECEIVE says that nothing has come. -/
def dropsData : ProgramCall → ProgramCall
  | .tcpTaken h most _ => .tcpTaken h most (.Err .WouldBlock)
  | call => call

theorem dropsData_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) :
    ¬ MeetsRfc (changed (replying dropsData)) := by
  intro meets
  have plain : Plain dropsData := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_, _, start, h, minted, calls, reads⟩ := answered plain withData (fun _ => by simp [withData])
    (fun _ f inside => by rcases List.mem_pair.mp inside with rfl | rfl <;> exact fromPeer_away ..) sources ports ipv4Ids
  obtain ⟨answer, next, filled, ran⟩ := public_net_calls_return start calls (.tcpRecvSlice h minted hello) trivial
  obtain ⟨o, meets⟩ := meets.onOne
  obtain ⟨s, steps, made, all, _, _, replay⟩ :=
    meets _ start (join calls (.cons (.tcpRecvSlice h minted hello answer next filled ran) (.nil _)))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  obtain ⟨g, _, _, _, _, before, _, _, _, _, tells, _⟩ := Replay.last replay
  obtain ⟨g₁, step, r₁, more₁, n₁, d, seq, rfl, k, outside⟩ := reads made early before
  have call : dropsData (obliging a.call) = .tcpTaken h hello.length (.Err .WouldBlock) :=
    congrArg (dropsData ∘ obliging) isA.said
  have tcp := tells.1.1
  simp only [replying] at tcp
  rw [call] at tcp
  obtain ⟨_, _, why⟩ := tcp
  cases why with
  | over _ _ _ _ _ _ reads => exact reads
  | none_ _ _ no => have shown := no.1 ▸ k.shown outside; cases shown

end

end StackAccept

#print axioms StackAccept.ignoresReset_refuted
#print axioms StackAccept.dropsData_refuted
