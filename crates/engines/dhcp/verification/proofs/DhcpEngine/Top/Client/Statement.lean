import DhcpEngine.Effect.Client.Admission
import FictionetEngineDhcp
import DhcpBehavior
import CoreProofs.Effect.Ring

/-! # What a run of the DHCP client meets, as the RFC spec states it

`clRunsRfc step wake` names only the translation (`FictionetEngineDhcp`, and
`fictionet_core`'s ring), the RFC spec (`rfc/dhcp`: `DhcpBehavior`,
`DhcpProtoSpec`), Aeneas, Lean core and `core/verification`
(`Machines.Storage.SliceLawful`, `QueueProofs.pos`). `Top/Client/Rfc.lean`
proves it of the public client calls.

What the program set is read from its `Builder` (`b`), never from the copy the
client keeps, so the statement also says that the copy is right. The client's
ghost fields (`lastDst`, `broadcastTried`, `noReuse`) are a triple, a stage
(the state before, the RFC event it is, the state after) is a triple, the
pump's rounds are a recursion on the fuel (`Nat.rec`), the steps of a list of
stages a `List.foldr` and the trace of the first `n` calls a `List.foldl`
over `List.range n`.

The notations are scoped (`open DhcpEngineRfc`), so that
`Top/Client/Check.lean`'s refutation states the same statement over the
mutant `step`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

/-- The zeroed buffer a send is encoded into fits (`sendBuffer`). -/
theorem clBufferFits : (List.replicate 1500 0#u8).length ≤ Usize.max := by
  rw [List.length_replicate]; scalar_tac

/-! ## Octets, addresses, phases and leases (`ofU8`, `ofBytes`, `ofU32`,
`ofU16`, `phaseOf`, `leaseOf`, `usesLease`) -/

scoped notation "clOct " x:max => (⟨UScalar.bv x⟩ : UInt8)
scoped notation "clOcts " l:max => List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) l
scoped notation "clIp " x:max => (UInt32.ofNat (x).val : UInt32)
scoped notation "clAddr " x:max => clIp (core.num.U32.from_be_bytes (x).octets)
scoped notation "clU16 " x:max => (UInt16.ofNat (x).val : UInt16)
scoped notation "clPhase " p:max =>
  ((fun x : Phase =>
    match x with
    | Phase.Init => Dhcp.ClientPhase.init
    | Phase.InitReboot => Dhcp.ClientPhase.initReboot
    | Phase.Selecting => Dhcp.ClientPhase.selecting
    | Phase.Requesting => Dhcp.ClientPhase.requesting
    | Phase.Bound => Dhcp.ClientPhase.bound
    | Phase.Renewing => Dhcp.ClientPhase.renewing
    | Phase.Rebinding => Dhcp.ClientPhase.rebinding
    | Phase.Rebooting => Dhcp.ClientPhase.rebooting
    | Phase.Informing => Dhcp.ClientPhase.informing
    | Phase.Informed => Dhcp.ClientPhase.informed
    | Phase.Stopped => Dhcp.ClientPhase.init) p)
scoped notation "clLease " l:max =>
  ({ addr := clAddr (l).configuration.address
     server := clAddr (l).server
     t1 := (l).t1.map (fun x : U64 => x.val)
     t2 := (l).t2.map (fun x : U64 => x.val)
     expiry := (l).expires.map (fun x : U64 => x.val) } : Dhcp.Lease)
scoped notation "clUses " p:max =>
  ((fun x : Phase =>
    match x with
    | Phase.Bound => true
    | Phase.Renewing => true
    | Phase.Rebinding => true
    | _ => false) p)
scoped notation "clHolds " p:max =>
  ((fun x : Phase =>
    match x with
    | Phase.Selecting => true
    | Phase.Requesting => true
    | _ => false) p)

/-! ## What the program set, and a received message (`msgOf`) -/

scoped notation "clHtype " b:max =>
  ((match (b).settings.hardware with
    | fictionet_engine_dhcp.Hardware.Ethernet _ => 1
    | fictionet_engine_dhcp.Hardware.Other kind _ => clOct kind) : UInt8)
scoped notation "clHw " b:max =>
  ((match (b).settings.hardware with
    | fictionet_engine_dhcp.Hardware.Ethernet address => clOcts address.val
    | fictionet_engine_dhcp.Hardware.Other _ address => clOcts address.val) : Dhcp.Bytes)
scoped notation "clCid " b:max =>
  ((match (b).settings.client_id with
    | ClientId.Absent => none
    | ClientId.Hardware => some (clHtype b :: clHw b)
    | ClientId.Octets x => some (clOcts x.val)) : Option Dhcp.Bytes)
scoped notation "clSeconds " t:max =>
  ((t).seconds.val + if (t).nanoseconds.val = 0 then 0 else 1)
scoped notation "clMsg " asRef:max r:max =>
  (match (core.convert.AsRef.as_ref asRef (r).payload).match with
    | .ok sl =>
      match Dhcp.decode (clOcts sl.val) with
      | .ok rd => rd.msg
      | .error _ => Dhcp.Examples.discoverMessage
    | _ => Dhcp.Examples.discoverMessage)

/-! ## The client's state as the RFC spec reads it (`stateOf`); the ghost
fields are `(lastDst, broadcastTried, noReuse, offers)` -/

scoped notation "clState " asRef:max b:max c:max g:max =>
  ({ phase := clPhase (c).phase
     xid := clIp (c).xid
     sentAt := (c).request_at.val
     processStartedAt := (c).started_at.val
     discoverSecs := clU16 (c).discover_secs
     discoverDst := clAddr (c).discover_destination
     offers := if clHolds (c).phase then (g).2.2.2 else []
     chosen := (c).chosen.map (fun o : Offer _ => clMsg asRef o.message)
     lease := (c).lease.map (fun l : Lease _ => clLease l)
     remembered := if clUses (c).phase then (c).lease.map (fun l : Lease _ => clLease l)
       else (c).remembered.map (fun l : Lease _ => clLease l)
     informAddr := (c).inform_address.map (fun a : core.net.ip_addr.Ipv4Addr => clAddr a)
     unicastLeft := 0
     lastDst := (g).1
     broadcastTried := (g).2.1
     clientId := clCid b
     htype := clHtype b
     hw := clHw b
     noReuse := (g).2.2.1
     checking := (c).candidate.map (fun l : Lease _ => clLease l)
     minLease := clSeconds ((b).settings.bound_lease_least) } : Dhcp.ClientState)

/-! ## The messages a stage queued (`itemsOf`, `sendsIn`, `sendToMessage`,
`sendToDest`, `bytesOf`, `labelOf`, `outsOf`) -/

scoped notation "clItems " B:max inst:max q:max =>
  ((match (Memory.coreconvertAsRefSelf_OutputsSliceOptionOutputInst inst
      |>.as_ref (q).slots).match with
    | .ok slots => (List.range (q).len.val).filterMap fun k =>
        (slots.val[QueueProofs.pos slots.val.length (q).head.val k]?).join
    | _ => []) : List (Output B))
scoped notation "clSends " B:max inst:max c:max c':max =>
  (((clItems B inst (c').outputs).drop (clItems B inst (c).outputs).length).filterMap
    fun o : Output B =>
    match o with
    | Output.Send s => some s
    | _ => none)
scoped notation "clBe32 " x:max =>
  ([UInt8.ofNat ((x).val / 16777216), UInt8.ofNat ((x).val / 65536),
    UInt8.ofNat ((x).val / 256), UInt8.ofNat (x).val] : Dhcp.Bytes)
scoped notation "clMsgOf " b:max s:max =>
  ({ op := .bootRequest
     htype := clHtype b
     hlen := UInt8.ofNat (clHw b).length
     hops := 0
     xid := clIp (s).xid
     secs := clU16 (s).secs
     broadcast := (s).broadcast
     reservedFlags := 0
     ciaddr := clAddr (s).ciaddr
     yiaddr := 0
     siaddr := 0
     giaddr := 0
     chaddr := (clHw b).take 16 ++ List.replicate (16 - (clHw b).length) 0
     sname := .text []
     file := .text []
     opts := fun c =>
       match c.toNat with
       | 50 => (s).requested_ip.map (fun x : core.net.ip_addr.Ipv4Addr => clOcts x.octets.val)
       | 51 => (s).lease_time.map (fun d : fictionet_engine_dhcp.Duration =>
           clBe32 ((fun y : fictionet_engine_dhcp.Duration =>
             match y with
             | .Seconds n => n
             | .Infinity => 4294967295#u32) d))
       | 53 => some [((fun k : SendType =>
           match k with
           | .Discover => Dhcp.MessageType.discover
           | .Request => Dhcp.MessageType.request
           | .Decline => Dhcp.MessageType.decline
           | .Release => Dhcp.MessageType.release
           | .Inform => Dhcp.MessageType.inform) (s).kind).code]
       | 54 => (s).server_id.map (fun x : core.net.ip_addr.Ipv4Addr => clOcts x.octets.val)
       | 55 =>
         match (s).prl with
         | .Omitted => none
         | .Configured => (b).settings.request_list.map (fun l : Slice U8 => clOcts l.val)
         | .Filtered =>
           (b).settings.request_list.map (fun l : Slice U8 => clOcts (l.val.filter
             (fun code : U8 => ((code != 51#u8) && (code != 58#u8)) && (code != 59#u8))))
       | 56 =>
         (fun x : Diagnostic =>
           match x with
           | .None => none
           | .InUse => some [65, 100, 100, 114, 101, 115, 115, 32, 105, 110, 32, 117, 115, 101]
           | .Released => some [82, 101, 108, 101, 97, 115, 101, 100]) (s).diagnostic
       | 57 => if (s).extras then
           some [UInt8.ofNat ((b).settings.message_bytes.val / 256),
             UInt8.ofNat (b).settings.message_bytes.val]
         else none
       | 60 => if (s).extras then
           (b).settings.vendor_class.map (fun l : Slice U8 => clOcts l.val)
         else none
       | 61 => clCid b
       | _ => none } : Dhcp.Message)
scoped notation "clDest " s:max =>
  ({ srcIp := some (clAddr (s).source)
     dstIp := clAddr (s).destination
     dstPort := Dhcp.serverPort
     linkBroadcast := (s).link_broadcast
     linkDst := none } : Dhcp.Dest)
scoped notation "clBytes " inst:max c:max send:max =>
  (match (Client.encode inst c send
      (Slice.from (List.replicate 1500 0#u8) clBufferFits)).match with
    | .ok (some n, out) => clOcts (out.val.take n.val)
    | _ => [])
scoped notation "clLabel " s:max e:max send:max =>
  (match e with
    | .boot none _ => Dhcp.ClientSend.discover (clAddr (send).destination)
    | .boot (some l) _ => .requestInitReboot l.addr
    | .startInform a _ => .inform a
    | .select o _ => .requestSelecting o (s).discoverSecs (s).discoverDst false
    | .timeT1 _ => match (s).lease with
      | some l => .requestRenewing l.addr l.server
      | none => .discover (clAddr (send).destination)
    | .timeT2 _ => match (s).lease with
      | some l => .requestRebinding l.addr
      | none => .discover (clAddr (send).destination)
    | .retransmit _ =>
      match (s).phase with
      | .requesting => match (s).chosen with
        | some o => .requestSelecting o (s).discoverSecs (clAddr (send).destination) true
        | none => .discover (clAddr (send).destination)
      | .rebooting => match (s).remembered with
        | some l => .requestInitReboot l.addr
        | none => .discover (clAddr (send).destination)
      | .renewing => match (s).lease with
        | some l => .requestRenewing l.addr l.server
        | none => .discover (clAddr (send).destination)
      | .rebinding => match (s).lease with
        | some l => .requestRebinding l.addr
        | none => .discover (clAddr (send).destination)
      | .informing => match (s).informAddr with
        | some a => .inform a
        | none => .discover (clAddr (send).destination)
      | _ => .discover (clAddr (send).destination)
    | .checked _ _ => match (s).checking with
      | some l => .decline l.addr l.server
      | none => .discover (clAddr (send).destination)
    | .release _ => match (s).lease with
      | some l => .release l.addr l.server
      | none => .discover (clAddr (send).destination)
    | _ => .discover (clAddr (send).destination) : Dhcp.ClientSend)
scoped notation "clOuts " inst:max b:max c:max s:max e:max sends:max =>
  ((sends).map fun send : Send =>
    (clLabel s e send, clMsgOf b send, clBytes inst c send, clDest send))

/-! ## The ghost fields after a step (`initSend`, `ghostNext`) -/

scoped notation "clInit " x:max =>
  ((fun y : Dhcp.ClientSend =>
    match y with
    | .discover _ => true
    | .requestSelecting .. => true
    | .requestInitReboot _ => true
    | .inform _ => true
    | _ => false) x)
scoped notation "clGhostNext " g:max s:max e:max c':max out:max =>
  ((match ((out).filter fun x : Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest =>
        clInit x.1).getLast? with
      | some x => (x.2.2).2.dstIp
      | none => (g).1,
    match ((out).filter fun x : Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest =>
        clInit x.1).getLast? with
      | some x =>
        if (e).isRetransmit then (g).2.1 || (x.2.2).2.dstIp == Dhcp.limitedBroadcast
        else (x.2.2).2.dstIp == Dhcp.limitedBroadcast
      | none => (g).2.1,
    match e with
      | .recv m _ _ =>
        if (s).phase = .rebooting ∧ clPhase (c').phase = .init ∧ m.msgType = some .nak then
          ((s).remembered.map (fun l : Dhcp.Lease => l.addr)).toList ++ (g).2.2.1
        else (g).2.2.1
      | .checked false _ =>
        match (s).checking with
        | some l => if (s).phase = .requesting then (g).2.2.1.filter (fun a => a ≠ l.addr)
          else (g).2.2.1
        | none => (g).2.2.1
      | _ => (g).2.2.1,
    match e with
      | .boot _ _ => []
      | .recv m _ _ =>
        @ite _ ((s).phase = .selecting ∧ (s).matches m ∧ Dhcp.selectableOffer m)
          (Classical.propDecidable _) ((g).2.2.2 ++ [m]) (g).2.2.2
      | .retransmit _ =>
        if (s).phase = .selecting ∧ clIp (c').xid ≠ (s).xid then [] else (g).2.2.2
      | _ => (g).2.2.2) : Dhcp.IPv4 × Bool × List Dhcp.IPv4 × List Dhcp.Message)

/-! ## The RFC event of a due timer and of a command (`eventOf`,
`commandEvent`) -/

scoped notation "clEventOf " asRef:max inst:max c:max t:max =>
  (match t with
    | Timer.Expire => some (Dhcp.ClientEvent.expire (c).now.val)
    | Timer.CandidateExpire => some (.expire (c).now.val)
    | Timer.Rebind => some (.timeT2 (c).now.val)
    | Timer.Renew => some (.timeT1 (c).now.val)
    | Timer.Choose =>
      match (Memory.coreconvertAsRefSelf_OffersSliceOptionOfferInst inst
          |>.as_ref (c).offers).match with
      | .ok rows =>
        match rows.val[0]? with
        | some (some o) => some (.select (clMsg asRef o.message) (c).now.val)
        | _ => none
      | _ => none
    | Timer.Start =>
      match (c).phase with
      | .InitReboot => some (.boot ((c).remembered.map (fun l : Lease _ => clLease l)) (c).now.val)
      | _ => some (.boot none (c).now.val)
    | Timer.Retry => some (.retransmit (c).now.val)
    | Timer.GiveUp => some (.giveUp (c).now.val) : Option Dhcp.ClientEvent)
scoped notation "clCommandEvent " cmd:max c:max c₁:max =>
  (match cmd with
    | Command.Boot _ | Command.NetworkChanged =>
      match (c₁).phase with
      | .InitReboot => Dhcp.ClientEvent.begin ((c₁).remembered.map (fun l : Lease _ => clLease l))
          (c).now.val
      | _ => .begin none (c).now.val
    | Command.Inform a => .startInform (clAddr a) (c).now.val
    | Command.RenewEarly => .timeT1 (c).now.val
    | Command.Release => .release (c).now.val : Dhcp.ClientEvent)

/-! ## The stages of a call (`Pumped`, `ChecksAddress`, `Untaken`,
`StagesOf`); a stage is `(before, event, after)` -/

scoped notation "clPumped " C:max asRef:max cl:max inst:max EInst:max entropy:max fuel:max c:max
    c':max rest:max =>
  (Nat.rec (motive := fun _ => C → C →
      List (C × Option Dhcp.ClientEvent × C) → Prop)
    (fun x x' r => x' = x ∧ r = [])
    (fun _ ih x x' r =>
      (Client.fire asRef cl inst EInst x entropy = ok (false, x) ∧ x' = x ∧ r = []) ∨
      ∃ t x₁ r', Client.timer asRef cl inst x = ok (some t) ∧
        Client.fire asRef cl inst EInst x entropy = ok (true, x₁) ∧ ih x₁ x' r' ∧
        r = (x, clEventOf asRef inst x t, x₁) :: r')
    fuel c c' rest)
scoped notation "clOwn " asRef:max cl:max inst:max EInst:max entropy:max c:max a:max o:max
    c₁:max e:max =>
  (match a with
    | Dhcp.ClientAction.Tick ms =>
      o = Dhcp.ClientObservation.Consumed ∧ e = none ∧ (c₁).now.val = (c).now.val + ms.val ∧
        c₁ = { c with now := (c₁).now }
    | Dhcp.ClientAction.Receive m =>
      o = Dhcp.ClientObservation.Consumed ∧ Client.input asRef cl inst EInst c entropy m = ok c₁ ∧
        e = (match (c).phase with
          | Phase.Stopped => none
          | _ => some (Dhcp.ClientEvent.recv (clMsg asRef m) false (c).now.val))
    | Dhcp.ClientAction.Probe addr r =>
      o = Dhcp.ClientObservation.Consumed ∧ (∃ l, (c).candidate = some l ∧ l.configuration.address = addr) ∧
        (match r with
          | ProbeResult.Clear => Client.bind asRef cl inst c = ok c₁
          | ProbeResult.InUse => Client.decline asRef cl inst EInst c entropy = ok c₁) ∧
        e = some (Dhcp.ClientEvent.checked
          (match r with | ProbeResult.Clear => false | ProbeResult.InUse => true) (c).now.val)
    | Dhcp.ClientAction.Command cmd =>
      o = Dhcp.ClientObservation.Consumed ∧
        Client.apply asRef cl inst EInst c entropy cmd = ok (Answer.Consumed, c₁) ∧
        e = some (clCommandEvent cmd c c₁)
    | Dhcp.ClientAction.Drain =>
      (∃ x, o = Dhcp.ClientObservation.Output (some x)) ∧ e = none ∧ ∃ x,
        fictionet_core.queue.Ring.pop (inst).coreconvertAsRefSelf_OutputsSliceOptionOutputInst
            (inst).coreconvertAsMutSelf_OutputsSliceOptionOutputInst (c).outputs =
          ok (some x, (c₁).outputs) ∧
        c₁ = { c with outputs := (c₁).outputs, release_ahead := (c₁).release_ahead })
scoped notation "clStagesOf " C:max asRef:max cl:max inst:max EInst:max entropy:max c:max a:max o:max
    c':max ss:max =>
  ((clUntaken inst c a o ∧ ss = [] ∧ c' = c) ∨
    ∃ (c₁ : C), ∃ (e : Option Dhcp.ClientEvent), ∃ rest,
      clOwn asRef cl inst EInst entropy c a o c₁ e ∧
      clPumped C asRef cl inst EInst entropy 3 c₁ c' rest ∧ ss = (c, e, c₁) :: rest)

/-! ## The trace (`stepsOf`, `traceOf`) -/

scoped notation "clSteps " B:max C:max asRef:max inst:max b:max g:max ss:max =>
  (List.foldr
    (fun (st : C × Option Dhcp.ClientEvent × C)
        (ih : Dhcp.IPv4 × Bool × List Dhcp.IPv4 × List Dhcp.Message →
          List (Dhcp.ClientRunStep ×
            (C × Option Dhcp.ClientEvent × C)) ×
          (Dhcp.IPv4 × Bool × List Dhcp.IPv4 × List Dhcp.Message))
        (h : Dhcp.IPv4 × Bool × List Dhcp.IPv4 × List Dhcp.Message) =>
      match st.2.1 with
      | none => ih h
      | some e =>
        let s := clState asRef b st.1 h
        let out := clOuts inst b st.1 s e (clSends B inst st.1 st.2.2)
        let h' := clGhostNext h s e st.2.2 out
        let r : Dhcp.ClientRunStep := ⟨s, e, clState asRef b st.2.2 h', out⟩
        let next := ih h'
        ((r, st) :: next.1, next.2))
    (fun h => ([], h)) ss g)
scoped notation "clTrace " B:max C:max asRef:max inst:max b:max stages:max k:max =>
  ((List.range k).foldl
    (fun (pre : List (Dhcp.ClientRunStep ×
        (C × Option Dhcp.ClientEvent × C)) ×
        (Dhcp.IPv4 × Bool × List Dhcp.IPv4 × List Dhcp.Message)) (i : Nat) =>
      (pre.1 ++ (clSteps B C asRef inst b pre.2 (stages i)).1,
        (clSteps B C asRef inst b pre.2 (stages i)).2))
    ([], (Dhcp.limitedBroadcast, false, [], [])))

/-! ## The random words of a trace and the strategy (`drawAt`, `wordAt`,
`contextAt`, `srcOf`, `retryCenter`, `pol`) -/

scoped notation "clDraw " EInst:max entropy:max i:max =>
  (match (Entropy.bounded EInst entropy (⟨BitVec.ofNat 64 i⟩ : U64) 2000#u64).match with
    | .ok x => UInt32.ofNat (min x.val 2000)
    | _ => 0)
scoped notation "clWord " EInst:max entropy:max i:max =>
  (match (Entropy.word EInst entropy i).match with
    | .ok w => UInt32.ofNat w.val
    | _ => 0)
scoped notation "clSrc " EInst:max entropy:max tr:max =>
  ({ xid := fun i => match (tr)[i]? with
       | some (_, st) => clWord EInst entropy st.1.entropy_index
       | none => 0
     jitter := fun start count =>
       match (List.range (tr).length).find? (fun j =>
           ((Dhcp.clientRetryContext (((tr).map (·.1)).take (j + 1))).map
             fun x : Nat × Nat × Nat => (x.1, x.2.1)) == some (start, count)) with
       | some j => match (tr)[j]? with
         | some (_, st) => clDraw EInst entropy (st.2.2.entropy_index.val - 1)
         | none => 0
       | none => 0 } : Dhcp.RandomSource)
scoped notation "clPol" => ((fun k w => min (4000 * 2 ^ k) 64000 - 1000 + w.toNat % 2001) : Dhcp.Backoff)

/-! ## What the run may assume, and what is due (`Timely`, `Built`,
`CloneLaw`, `DueBy`) -/

scoped notation "clBuilt " asRef:max m:max => (∃ p, Received.new asRef p = ok (some m))
scoped notation "clCloneLaw " asRef:max cl:max =>
  (∀ b b', core.clone.Clone.clone cl b = ok b' →
    core.convert.AsRef.as_ref asRef b' = core.convert.AsRef.as_ref asRef b)
scoped notation "clDueBy " src:max tr:max now:max =>
  (∀ r ∈ (tr).getLast?,
    (∀ l, r.s'.lease = some l →
      (r.s'.phase = .bound → ∀ t, l.t1 = some t → now < t) ∧
      (r.s'.phase = .renewing → ∀ t, l.t2 = some t → now < t) ∧
      (r.s'.usesAddress = true → ∀ t, l.expiry = some t → now < t)) ∧
    (∀ l t, r.s'.checking = some l → l.expiry = some t → now < t) ∧
    (r.s'.retryWaiting = true → ∀ start count sent,
      Dhcp.clientRetryContext tr = some (start, count, sent) →
      now ≤ sent + clPol count ((src).jitter start count)))

/-! ## The statement -/

/-- Every run of the public calls from
`Builder::build_in`, for every builder whose settings it accepts, every
lawful memory, every payload type whose clones hold the same octets and every
entropy source, whose received messages `Received::new` built and whose clock
never passes the client's wake moment, cuts into stages whose trace
`Dhcp.ClientRunOk` allows with the run's random words and the strategy
`clPol`, which meets `Dhcp.ClientRandomMust`; after every call no deadline is
overdue, and `wake` names no moment before the client's own time, the last moment of the clock where
that is past it: a wake that starts again from zero there is refused. The hardware address, the client identifier, the known server and
what each message says of them are the builder's. -/
scoped notation "clRunsRfc " step:max wake:max =>
  ∀ {A B M O Q V W S E : Type}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E),
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst
        inst.coreconvertAsMutSelf_OffersSliceOptionOfferInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
        inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
        inst.coreconvertAsMutSelf_ValuesSliceU8Inst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_VendorsSliceSpanInst
        inst.coreconvertAsMutSelf_VendorsSliceSpanInst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
        inst.coreconvertAsMutSelf_ScratchSliceU8Inst →
    clCloneLaw asRef cl →
    ∀ (b : builder.Builder A) (opened : fictionet_core.Time) (arenas : Arenas B M O Q V W S) (c0 : Client B M O Q V W S),
      builder.Builder.build_in inst b opened arenas = ok (.Ok c0) →
      ∀ (entropy : E) (n : Nat) (st : Nat → Client B M O Q V W S)
        (act : Nat → clPort B) (obs : Nat → clObs B),
        st 0 = c0 →
        (∀ i < n, (step) asRef cl inst EInst (st i) entropy (act i) = ok (obs i, st (i + 1))) →
        (∀ i < n, clTimely asRef cl inst (st i) (act i)) →
        (∀ i < n, ∀ t m, act i = Dhcp.ClientPort.Receive t m → clBuilt asRef m) →
        Dhcp.ClientRandomMust clPol id ∧
        ∃ stages : Nat → List (Client B M O Q V W S × Option Dhcp.ClientEvent ×
            Client B M O Q V W S),
          (∀ i < n, Dhcp.ClientCut (fun t : fictionet_core.Time => t.micros.val / 1000) (fun d : U64 => d.val)
            (fun c : Client B M O Q V W S => opened.micros.val / 1000 + c.now.val)
            (fun c t => clBadTime (opened.micros.val / 1000) c t)
            (fun c t => clReturn asRef cl inst (opened.micros.val / 1000) c t)
            (fun c a o c' ss =>
              clStagesOf (Client B M O Q V W S) asRef cl inst EInst entropy c a o c' ss)
            (st i) (act i) (obs i) (st (i + 1)) (stages i)) ∧
          let tr := fun k => (clTrace B (Client B M O Q V W S) asRef inst b stages k).1
          Dhcp.ClientRunOk (clHtype b) (clHw b)
            (b.settings.known_server.map fun x : core.net.ip_addr.Ipv4Addr => clAddr x)
            (clSrc EInst entropy (tr n)) clPol id ((tr n).map (·.1)) ∧
          ∀ k ≤ n, clDueBy (clSrc EInst entropy (tr n)) ((tr k).map (·.1)) (st k).now.val ∧
            ∀ at_, (wake) asRef cl inst (st k) = ok (some at_) →
              min ((opened.micros.val / 1000 + (st k).now.val) * 1000) U64.max ≤ at_.micros.val

end DhcpEngineRfc
