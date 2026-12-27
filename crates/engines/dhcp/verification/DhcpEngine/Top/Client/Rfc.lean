import DhcpEngine.Top.Client.Top

/-! # The DHCP client's top theorem, as the RFC spec states it

`client_meets_rfc_rfc` is `DhcpClientTop.client_meets_rfc` with every view
of `DhcpEngineClientView` written out through the notations below, so that
its statement names only the translation (`FictionetEngineDhcp`, and
`fictionet_core`'s queue), the RFC spec (`rfc/dhcp`: `DhcpBehavior`,
`DhcpProtoSpec`), Aeneas, Lean core and `core/verification`
(`Machines.Storage.SliceLawful`, `QueueProofs.pos`). The client's ghost
fields (`lastDst`, `broadcastTried`, `noReuse`) are a triple, a stage (the
state before, the RFC event it is, the state after) is a triple, the pump's
rounds are a recursion on the fuel (`Nat.rec`), the steps of a list of
stages a `List.foldr` and the trace of the first `n` calls a `List.foldl`
over `List.range n`.

The notations are scoped (`open DhcpEngineRfc`), so that
`DhcpEngineClientCheck`'s refutation states the same statement
(`clRunsRfc`) over the mutant `step`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

/-- The empty slice fits (`valsOf`'s fallback). -/
theorem clNilFits : ([] : List U8).length ≤ Usize.max := by scalar_tac

/-- The zeroed buffer a send is encoded into fits (`sendBuffer`). -/
theorem clBufferFits : (List.replicate 1500 0#u8).length ≤ Usize.max := by
  rw [List.length_replicate]; scalar_tac

/-! ## Octets, addresses, phases and leases (`ofU8`, `ofBytes`, `ofU32`,
`ofU16`, `phaseOf`, `leaseOf`, `usesLease`) -/

scoped notation "clOct " x:max => (⟨UScalar.bv x⟩ : UInt8)
scoped notation "clOcts " l:max => List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) l
scoped notation "clIp " x:max => (UInt32.ofNat (x).val : UInt32)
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
  ({ addr := clIp (l).configuration.address
     server := clIp (l).server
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

/-! ## The configuration's octets (`hwOf`, `spanOctets`, `clientIdOf`,
`valsOf`) and a received message (`msgOf`) -/

scoped notation "clHw " cfg:max => ((cfg).chaddr.val.take (cfg).hlen.val)
scoped notation "clSpan " vals:max sp:max =>
  (if (sp).start.val + (sp).length.val ≤ (vals).length then
    ((vals).drop (sp).start.val).take (sp).length.val
  else [])
scoped notation "clCid " cfg:max vals:max =>
  ((fun x : ClientId =>
    match x with
    | ClientId.Absent => none
    | ClientId.Hardware => some ((cfg).htype :: clHw cfg)
    | ClientId.Octets span => some (clSpan vals span)) (cfg).client_id)
scoped notation "clVals " inst:max c:max =>
  (match (Memory.coreconvertAsRefSelf_ValuesSliceU8Inst inst |>.as_ref (c).arenas.values).match with
    | .ok v => v
    | _ => Slice.from [] clNilFits)
scoped notation "clMsg " asRef:max r:max =>
  (match (core.convert.AsRef.as_ref asRef (r).payload).match with
    | .ok sl =>
      match Dhcp.decode (clOcts sl.val) with
      | .ok rd => rd.msg
      | .error _ => Dhcp.Examples.discoverMessage
    | _ => Dhcp.Examples.discoverMessage)

/-! ## The client's state as the RFC spec reads it (`stateOf`); the ghost
fields are `(lastDst, broadcastTried, noReuse, offers)` -/

scoped notation "clState " asRef:max inst:max c:max g:max =>
  ({ phase := clPhase (c).phase
     xid := clIp (c).xid
     sentAt := (c).request_at.val
     processStartedAt := (c).started_at.val
     discoverSecs := clU16 (c).discover_secs
     discoverDst := clIp (c).discover_destination
     offers := if clHolds (c).phase then (g).2.2.2 else []
     chosen := (c).chosen.map (fun o : Offer _ => clMsg asRef o.message)
     lease := (c).lease.map (fun l : Lease _ => clLease l)
     remembered := if clUses (c).phase then (c).lease.map (fun l : Lease _ => clLease l)
       else (c).remembered.map (fun l : Lease _ => clLease l)
     informAddr := (c).inform_address.map (fun a : U32 => clIp a)
     unicastLeft := 0
     lastDst := (g).1
     broadcastTried := (g).2.1
     clientId := (clCid (c).config (clVals inst c).val).map (fun l : List U8 => clOcts l)
     htype := clOct (c).config.htype
     hw := clOcts (clHw (c).config)
     noReuse := (g).2.2.1
     checking := (c).candidate.map (fun l : Lease _ => clLease l)
     minLease := (c).config.lease_seconds_min.val } : Dhcp.ClientState)

/-! ## The messages a stage queued (`itemsOf`, `sendsIn`, `sendToMessage`,
`sendToDest`, `bytesOf`, `labelOf`, `outsOf`) -/

scoped notation "clItems " q:max n:max =>
  ((List.range (q).len.val).filterMap fun k =>
    ((q).slots.val[QueueProofs.pos (n).val (q).head.val k]?).join)
scoped notation "clSends " c:max c':max n:max =>
  (((clItems (c').outputs n).drop (clItems (c).outputs n).length).filterMap fun o =>
    match o with
    | Output.Send s => some s
    | _ => none)
scoped notation "clBe32 " x:max =>
  ([UInt8.ofNat ((x).val / 16777216), UInt8.ofNat ((x).val / 65536),
    UInt8.ofNat ((x).val / 256), UInt8.ofNat (x).val] : Dhcp.Bytes)
scoped notation "clMsgOf " cfg:max vals:max s:max =>
  ({ op := .bootRequest
     htype := clOct (cfg).htype
     hlen := UInt8.ofNat (clHw cfg).length
     hops := 0
     xid := clIp (s).xid
     secs := clU16 (s).secs
     broadcast := (s).broadcast
     reservedFlags := 0
     ciaddr := clIp (s).ciaddr
     yiaddr := 0
     siaddr := 0
     giaddr := 0
     chaddr := (clOcts (clHw cfg)).take 16 ++ List.replicate (16 - (clHw cfg).length) 0
     sname := .text []
     file := .text []
     opts := fun c =>
       match c.toNat with
       | 50 => (s).requested_ip.map (fun x : U32 => clBe32 x)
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
       | 54 => (s).server_id.map (fun x : U32 => clBe32 x)
       | 55 =>
         match (s).prl with
         | .Omitted => none
         | .Configured => (cfg).prl.map (fun sp : server.config.Span => clOcts (clSpan vals sp))
         | .Filtered =>
           (cfg).prl.map (fun sp : server.config.Span => clOcts ((clSpan vals sp).filter
             (fun code : U8 => ((code != 51#u8) && (code != 58#u8)) && (code != 59#u8))))
       | 56 =>
         (fun x : Diagnostic =>
           match x with
           | .None => none
           | .InUse => some [65, 100, 100, 114, 101, 115, 115, 32, 105, 110, 32, 117, 115, 101]
           | .Released => some [82, 101, 108, 101, 97, 115, 101, 100]) (s).diagnostic
       | 57 => if (s).extras then
           some [UInt8.ofNat ((cfg).maximum_size.val / 256), UInt8.ofNat (cfg).maximum_size.val]
         else none
       | 60 => if (s).extras then
           (cfg).vendor_class.map (fun sp : server.config.Span => clOcts (clSpan vals sp))
         else none
       | 61 => (clCid cfg vals).map (fun l : List U8 => clOcts l)
       | _ => none } : Dhcp.Message)
scoped notation "clDest " s:max =>
  ({ srcIp := some (clIp (s).source)
     dstIp := clIp (s).destination
     dstPort := Dhcp.serverPort
     linkBroadcast := (s).link_broadcast
     linkDst := none } : Dhcp.Dest)
scoped notation "clBytes " cfg:max vals:max send:max =>
  (match (Send.encode send cfg vals
      (Slice.from (List.replicate 1500 0#u8) clBufferFits)).match with
    | .ok (some n, out) => clOcts (out.val.take n.val)
    | _ => [])
scoped notation "clLabel " s:max e:max send:max =>
  (match e with
    | .boot none _ => Dhcp.ClientSend.discover (clIp (send).destination)
    | .boot (some l) _ => .requestInitReboot l.addr
    | .startInform a _ => .inform a
    | .select o _ => .requestSelecting o (s).discoverSecs (s).discoverDst false
    | .timeT1 _ => match (s).lease with
      | some l => .requestRenewing l.addr l.server
      | none => .discover (clIp (send).destination)
    | .timeT2 _ => match (s).lease with
      | some l => .requestRebinding l.addr
      | none => .discover (clIp (send).destination)
    | .retransmit _ =>
      match (s).phase with
      | .requesting => match (s).chosen with
        | some o => .requestSelecting o (s).discoverSecs (clIp (send).destination) true
        | none => .discover (clIp (send).destination)
      | .rebooting => match (s).remembered with
        | some l => .requestInitReboot l.addr
        | none => .discover (clIp (send).destination)
      | .renewing => match (s).lease with
        | some l => .requestRenewing l.addr l.server
        | none => .discover (clIp (send).destination)
      | .rebinding => match (s).lease with
        | some l => .requestRebinding l.addr
        | none => .discover (clIp (send).destination)
      | .informing => match (s).informAddr with
        | some a => .inform a
        | none => .discover (clIp (send).destination)
      | _ => .discover (clIp (send).destination)
    | .checked _ _ => match (s).checking with
      | some l => .decline l.addr l.server
      | none => .discover (clIp (send).destination)
    | .release _ => match (s).lease with
      | some l => .release l.addr l.server
      | none => .discover (clIp (send).destination)
    | _ => .discover (clIp (send).destination) : Dhcp.ClientSend)
scoped notation "clOuts " cfg:max vals:max s:max e:max sends:max =>
  ((sends).map fun send : Send =>
    (clLabel s e send, clMsgOf cfg (vals).val send, clBytes cfg vals send, clDest send))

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

scoped notation "clEventOf " asRef:max c:max t:max =>
  (match t with
    | Timer.Expire => some (Dhcp.ClientEvent.expire (c).now.val)
    | Timer.CandidateExpire => some (.expire (c).now.val)
    | Timer.Rebind => some (.timeT2 (c).now.val)
    | Timer.Renew => some (.timeT1 (c).now.val)
    | Timer.Choose =>
      match (c).offers.val[0]? with
      | some (some o) => some (.select (clMsg asRef o.message) (c).now.val)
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
    | Command.Inform a => .startInform (clIp a) (c).now.val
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
        r = (x, clEventOf asRef x t, x₁) :: r')
    fuel c c' rest)
scoped notation "clUntaken " c:max a:max o:max =>
  (match a with
    | Action.Tick _ => o = Observation.Refused
    | Action.Receive _ => o ≠ Observation.Consumed
    | Action.Probe addr _ => o ≠ Observation.Consumed ∨
        ¬ (∃ l, (c).candidate = some l ∧ l.configuration.address = addr)
    | Action.Command _ => o ≠ Observation.Consumed
    | Action.Drain => o = Observation.Output none ∨ o = Observation.Refused)
scoped notation "clOwn " asRef:max cl:max inst:max EInst:max entropy:max c:max a:max o:max
    c₁:max e:max =>
  (match a with
    | Action.Tick ms =>
      o = Observation.Consumed ∧ e = none ∧ (c₁).now.val = (c).now.val + ms.val ∧
        c₁ = { c with now := (c₁).now }
    | Action.Receive m =>
      o = Observation.Consumed ∧ Client.input asRef cl inst EInst c entropy m = ok c₁ ∧
        e = (match (c).phase with
          | Phase.Stopped => none
          | _ => some (Dhcp.ClientEvent.recv (clMsg asRef m) false (c).now.val))
    | Action.Probe addr r =>
      o = Observation.Consumed ∧ (∃ l, (c).candidate = some l ∧ l.configuration.address = addr) ∧
        (match r with
          | ProbeResult.Clear => Client.bind asRef cl inst c = ok c₁
          | ProbeResult.InUse => Client.decline asRef cl inst EInst c entropy = ok c₁) ∧
        e = some (Dhcp.ClientEvent.checked
          (match r with | ProbeResult.Clear => false | ProbeResult.InUse => true) (c).now.val)
    | Action.Command cmd =>
      o = Observation.Consumed ∧
        Client.apply asRef cl inst EInst c entropy cmd = ok (Answer.Consumed, c₁) ∧
        e = some (clCommandEvent cmd c c₁)
    | Action.Drain =>
      (∃ x, o = Observation.Output (some x)) ∧ e = none ∧ ∃ x,
        fictionet_core.queue.Queue.pop (c).outputs = ok (some x, (c₁).outputs) ∧
        c₁ = { c with outputs := (c₁).outputs, release_ahead := (c₁).release_ahead })
scoped notation "clStagesOf " C:max asRef:max cl:max inst:max EInst:max entropy:max c:max a:max o:max
    c':max ss:max =>
  ((clUntaken c a o ∧ ss = [] ∧ c' = c) ∨
    ∃ (c₁ : C), ∃ (e : Option Dhcp.ClientEvent), ∃ rest,
      clOwn asRef cl inst EInst entropy c a o c₁ e ∧
      clPumped C asRef cl inst EInst entropy 3 c₁ c' rest ∧ ss = (c, e, c₁) :: rest)

/-! ## The trace (`stepsOf`, `traceOf`) -/

scoped notation "clSteps " C:max asRef:max inst:max n:max g:max ss:max =>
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
        let s := clState asRef inst st.1 h
        let out := clOuts st.1.config (clVals inst st.1) s e (clSends st.1 st.2.2 n)
        let h' := clGhostNext h s e st.2.2 out
        let r : Dhcp.ClientRunStep := ⟨s, e, clState asRef inst st.2.2 h', out⟩
        let next := ih h'
        ((r, st) :: next.1, next.2))
    (fun h => ([], h)) ss g)
scoped notation "clTrace " C:max asRef:max inst:max n:max stages:max k:max =>
  ((List.range k).foldl
    (fun (pre : List (Dhcp.ClientRunStep ×
        (C × Option Dhcp.ClientEvent × C)) ×
        (Dhcp.IPv4 × Bool × List Dhcp.IPv4 × List Dhcp.Message)) (i : Nat) =>
      (pre.1 ++ (clSteps C asRef inst n pre.2 (stages i)).1,
        (clSteps C asRef inst n pre.2 (stages i)).2))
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

scoped notation "clTimely " asRef:max cl:max inst:max c:max a:max =>
  (match a with
    | Action.Tick ms => ∀ w, Client.wake asRef cl inst c = ok (some w) → (c).now.val + ms.val ≤ w.val
    | _ => True)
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

/-- Every run of the client whose `step` is `step`, from `Client::new`, on
every configuration it accepts, every lawful memory, every payload type
whose clones hold the same octets and every entropy source, whose received
messages `Received::new` built and whose clock never passes the client's
wake moment, cuts into stages whose trace `Dhcp.ClientRunOk` allows with the
run's random words and the strategy `clPol`, which meets
`Dhcp.ClientRandomMust`; after every call no deadline is overdue. -/
scoped notation "clRunsRfc " step:max =>
  ∀ {B M V D W S E : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M V D W S) (EInst : Entropy E),
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
        inst.coreconvertAsMutSelf_ScratchSliceU8Inst →
    Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
        inst.coreconvertAsMutSelf_ValuesSliceU8Inst →
    clCloneLaw asRef cl →
    ∀ (config : ClientConfig) (arenas : Arenas M V D W S) (c0 : Client B M V D W S OFFERS OUT),
      Client.new OFFERS OUT asRef cl inst config arenas = ok (some c0) →
      ∀ (entropy : E) (n : Nat) (st : Nat → Client B M V D W S OFFERS OUT)
        (act : Nat → Action B) (obs : Nat → Observation B),
        st 0 = c0 →
        (∀ i < n, (step) asRef cl inst EInst (st i) entropy (act i) = ok (obs i, st (i + 1))) →
        (∀ i < n, clTimely asRef cl inst (st i) (act i)) →
        (∀ i < n, ∀ m, act i = Action.Receive m → clBuilt asRef m) →
        Dhcp.ClientRandomMust clPol id ∧
        ∃ stages : Nat → List (Client B M V D W S OFFERS OUT × Option Dhcp.ClientEvent ×
            Client B M V D W S OFFERS OUT),
          (∀ i < n, clStagesOf (Client B M V D W S OFFERS OUT) asRef cl inst EInst entropy (st i) (act i) (obs i) (st (i + 1))
            (stages i)) ∧
          let tr := fun k => (clTrace (Client B M V D W S OFFERS OUT) asRef inst OUT stages k).1
          Dhcp.ClientRunOk (clOct config.htype) (clOcts (clHw config))
            (config.known_server.map fun x : U32 => clIp x)
            (clSrc EInst entropy (tr n)) clPol id ((tr n).map (·.1)) ∧
          ∀ k ≤ n, clDueBy (clSrc EInst entropy (tr n)) ((tr k).map (·.1)) (st k).now.val

/-! ## The views are the notations -/

open DhcpClientView

namespace ClientViews

section Views

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The ghost fields as a tuple. -/
def gT (g : Ghost) : Dhcp.IPv4 × Bool × List Dhcp.IPv4 × List Dhcp.Message :=
  (g.lastDst, g.broadcastTried, g.noReuse, g.offers)

/-- A stage as a triple. -/
def sT (st : Stage (Client B M V D W S OFFERS OUT)) :
    Client B M V D W S OFFERS OUT × Option Dhcp.ClientEvent × Client B M V D W S OFFERS OUT :=
  (st.before, st.event, st.after)

/-- A step of the trace with its stage as a triple. -/
def pT (p : Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)) :
    Dhcp.ClientRunStep ×
      (Client B M V D W S OFFERS OUT × Option Dhcp.ClientEvent × Client B M V D W S OFFERS OUT) :=
  (p.1, sT p.2)

theorem state_eq (c : Client B M V D W S OFFERS OUT) (g : Ghost) :
    stateOf asRef inst c g = clState asRef inst c (gT g) := rfl

theorem outs_eq (c c' : Client B M V D W S OFFERS OUT) (s : Dhcp.ClientState) (e : Dhcp.ClientEvent) :
    outsOf c.config (valsOf inst c) s e (sendsIn c c') =
      clOuts c.config (clVals inst c) s e (clSends c c' OUT) := rfl

theorem ghost_eq (g : Ghost) (s : Dhcp.ClientState) (e : Dhcp.ClientEvent)
    (c' : Client B M V D W S OFFERS OUT)
    (out : List (Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest)) :
    gT (ghostNext g s e c' out) = clGhostNext (gT g) s e c' out := rfl

theorem steps_eq (ss : List (Stage (Client B M V D W S OFFERS OUT))) (g : Ghost) :
    ((stepsOf asRef inst g ss).1.map pT, gT (stepsOf asRef inst g ss).2) =
      clSteps (Client B M V D W S OFFERS OUT) asRef inst OUT (gT g) (ss.map sT) := by
  induction ss generalizing g with
  | nil => rfl
  | cons st rest ih =>
    obtain ⟨b, ev, a⟩ := st
    cases ev with
    | none => exact ih g
    | some e =>
      have ih' := ih (ghostNext g (stateOf asRef inst b g) e a
        (outsOf b.config (valsOf inst b) (stateOf asRef inst b g) e (sendsIn b a)))
      exact congrArg (fun p => (pT (_, ⟨b, some e, a⟩) :: p.1, p.2)) ih'

theorem trace_eq (stages : Nat → List (Stage (Client B M V D W S OFFERS OUT))) (k : Nat) :
    ((traceOf asRef inst stages k).1.map pT, gT (traceOf asRef inst stages k).2) =
      clTrace (Client B M V D W S OFFERS OUT) asRef inst OUT (fun i => (stages i).map sT) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ← ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← steps_eq]
    simp [traceOf]

theorem trace_fst (stages : Nat → List (Stage (Client B M V D W S OFFERS OUT))) (k : Nat) :
    (clTrace (Client B M V D W S OFFERS OUT) asRef inst OUT (fun i => (stages i).map sT) k).1 =
      (traceOf asRef inst stages k).1.map pT := by
  rw [← trace_eq]

theorem src_eq (entropy : E) (tr : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) :
    srcOf EInst entropy tr = clSrc EInst entropy (tr.map pT) := by
  unfold srcOf
  congr 1
  · funext i
    rw [List.getElem?_map]
    cases tr[i]? <;> rfl
  · funext start count
    have hm : (tr.map pT).map (·.1) = tr.map (·.1) := by
      rw [List.map_map]; rfl
    rw [List.length_map, hm]
    unfold contextAt
    cases (List.range tr.length).find? _ with
    | none => rfl
    | some j =>
      dsimp only
      rw [List.getElem?_map]
      cases tr[j]? <;> rfl

theorem pumped_eq (entropy : E) {fuel : Nat} {c c' : Client B M V D W S OFFERS OUT}
    {rest : List (Stage (Client B M V D W S OFFERS OUT))}
    (h : Pumped asRef cl inst EInst entropy fuel c c' rest) :
    clPumped (Client B M V D W S OFFERS OUT) asRef cl inst EInst entropy fuel c c' (rest.map sT) := by
  induction h with
  | spent c => exact ⟨rfl, rfl⟩
  | idle fuel c hf => exact Or.inl ⟨hf, rfl, rfl⟩
  | fired fuel c c₁ c' rest t ht hf _ ih =>
    exact Or.inr ⟨t, c₁, rest.map sT, ⟨ht, hf, ih, rfl⟩⟩

end Views

end ClientViews

open ClientViews

/-- `MeetsRfc` for every memory, entropy and payload type is the
written-out statement. -/
theorem client_rfc_of_meets
    (h : ∀ {B M V D W S E : Type} {OFFERS OUT : Usize}
      (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
      (inst : Memory M V D W S) (EInst : Entropy E),
      MeetsRfc (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst) :
    clRunsRfc Client.step := by
  intro B M V D W S E OFFERS OUT asRef cl inst EInst hs hv hcl
  obtain ⟨hrand, hrun⟩ := h (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst hs hv hcl
  intro config arenas c0 hnew entropy n st act obs h0 hstep htime hbuilt
  obtain ⟨stages, hst, hok, hdue⟩ := hrun config arenas c0 hnew entropy n st act obs h0 hstep
    htime hbuilt
  refine ⟨hrand, fun i => (stages i).map sT, fun i hi => ?_, ?_⟩
  · have h := hst i hi
    dsimp only
    generalize act i = a at h ⊢
    rcases h with ⟨hu, h1, h2⟩ | h
    · left
      refine ⟨?_, by rw [h1]; rfl, h2⟩
      cases a <;> exact hu
    · right
      cases a with
      | Tick ms =>
        obtain ⟨ho, n, rest, ⟨hn, hp, h3⟩⟩ := h
        exact ⟨{ st i with now := n }, none, rest.map sT, ⟨⟨ho, rfl, hn, rfl⟩,
          pumped_eq asRef cl inst EInst entropy hp, by rw [h3]; rfl⟩⟩
      | Receive m =>
        obtain ⟨ho, c₁, rest, ⟨hi', hp, h3⟩⟩ := h
        exact ⟨c₁, _, rest.map sT, ⟨⟨ho, hi', rfl⟩, pumped_eq asRef cl inst EInst entropy hp,
          by rw [h3]; rfl⟩⟩
      | Probe addr r =>
        obtain ⟨ho, hl, c₁, ⟨rest, hb, hp, h3⟩⟩ := h
        exact ⟨c₁, _, rest.map sT, ⟨⟨ho, hl, hb, rfl⟩, pumped_eq asRef cl inst EInst entropy hp,
          by rw [h3]; rfl⟩⟩
      | Command cmd =>
        obtain ⟨ho, c₁, rest, ⟨hc, hp, h3⟩⟩ := h
        exact ⟨c₁, _, rest.map sT, ⟨⟨ho, hc, rfl⟩, pumped_eq asRef cl inst EInst entropy hp,
          by rw [h3]; rfl⟩⟩
      | Drain =>
        obtain ⟨ho, q, x, ⟨ra, rest, hq, ⟨hp, h3⟩⟩⟩ := h
        exact ⟨{ st i with outputs := q, release_ahead := ra }, none, rest.map sT,
          ⟨⟨ho, rfl, x, ⟨hq, rfl⟩⟩, pumped_eq asRef cl inst EInst entropy hp, by rw [h3]; rfl⟩⟩
  · dsimp only
    have hmap : ∀ k, ((traceOf asRef inst stages k).1.map pT).map (·.1) =
        (traceOf asRef inst stages k).1.map (·.1) := fun k => by rw [List.map_map]; rfl
    have hok' := hok
    have hdue' := hdue
    rw [src_eq] at hok' hdue'
    simp only [hmap] at hok' hdue'
    simp only [trace_fst, hmap]
    exact ⟨hok', hdue'⟩

/-- The client's top theorem, stated against the RFC spec alone: every run
of the translated client from `Client::new`, on every configuration it
accepts, every lawful memory and every entropy source, is cut into stages
whose trace `Dhcp.ClientRunOk` allows, and after every call no deadline of
the spec is overdue. -/
theorem client_meets_rfc_rfc : clRunsRfc Client.step :=
  client_rfc_of_meets (fun asRef cl inst EInst => DhcpClientTop.client_meets_rfc asRef cl inst EInst)

#print axioms client_meets_rfc_rfc

end DhcpEngineRfc
