import DhcpEngine.Top.Server.Send.Rfc
import DhcpEngine.Top.Server.Check
import DhcpEngine.Top.Server.Send.Check
import DhcpEngine.Top.Check
import DhcpServerRun
import DhcpConformsCheck

/-! # The refutation for both timers wherever a reply can carry them

The mutant `mutReceive` is a `receive` that answers every datagram with a
DHCPOFFER of an hour's lease from 192.168.0.1 that carries no T1 and no T2
(`mutMsg`). `refutes_timers`: the statement `srvBothRfc` fails for it, on
the one-call run from `DhcpServerCheck.s0`. The request of that run is the
spec's example DHCPDISCOVER, the configuration selects no parameter for it,
and the same offer with T1 and T2 at the RFC 2131 section 4.4.5 defaults
(`fullMsg`) meets every MUST on the reply: so both timers can be returned,
and the mutant returns neither. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerCheck

namespace DhcpServerBothCheck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-! ## The offer without timers and the offer with them -/

/-- The options of the offer: the message type, the server identifier
192.168.0.1, an hour's lease and the 'message' option "OK". -/
def mutOpts : List (UInt8 × Dhcp.Bytes) :=
  [(53, [2]), (54, [192, 168, 0, 1]), (51, [0, 0, 14, 16]), (56, [79, 75])]

/-- T1 and T2 at the §4.4.5 defaults of an hour's lease. -/
def timerOpts : List (UInt8 × Dhcp.Bytes) := [(58, [0, 0, 7, 8]), (59, [0, 0, 12, 78])]

/-- The offer the mutant sends: no timers. -/
def mutMsg : Dhcp.Message := { Dhcp.Run.offer with opts := Dhcp.collect mutOpts }

/-- The same offer with both timers. -/
def fullMsg : Dhcp.Message := { Dhcp.Run.offer with opts := Dhcp.collect (mutOpts ++ timerOpts) }

def mutBytes : Dhcp.Bytes :=
  Dhcp.Run.replyHeader ++ List.replicate 192 0 ++ Dhcp.cookie ++
    [53, 1, 2, 54, 4, 192, 168, 0, 1, 51, 4, 0, 0, 14, 16, 56, 2, 79, 75, 255]

def fullBytes : Dhcp.Bytes :=
  Dhcp.Run.replyHeader ++ List.replicate 192 0 ++ Dhcp.cookie ++
    [53, 1, 2, 54, 4, 192, 168, 0, 1, 51, 4, 0, 0, 14, 16, 56, 2, 79, 75, 58, 4, 0, 0, 7, 8,
      59, 4, 0, 0, 12, 78, 255]

theorem mut_decode : Dhcp.decode mutBytes = .ok ⟨mutMsg, mutOpts, []⟩ :=
  Dhcp.decode_eq_of_check (by decide +kernel)

theorem full_conforms : Dhcp.Conforms fullBytes fullMsg :=
  Dhcp.conforms_of_check (by decide +kernel)

theorem decode_nil : Dhcp.decode [] = .error .tooShort := by
  with_unfolding_all rfl

/-! ## Every MUST on `fullMsg` -/

/-- Options after those a code does not name leave its value alone. -/
theorem collect_append_ne (l t : List (UInt8 × Dhcp.Bytes)) (c : UInt8)
    (h : ∀ p ∈ t, p.1 ≠ c) : Dhcp.collect (l ++ t) c = Dhcp.collect l c := by
  unfold Dhcp.collect
  rw [List.filter_append]
  have : t.filter (fun p => p.1 == c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp [h p hp]
  rw [this, List.append_nil]

/-- Away from the timers, the two offers agree. -/
theorem full_other (c : UInt8) (h58 : c ≠ 58) (h59 : c ≠ 59) : fullMsg.opts c = mutMsg.opts c := by
  show Dhcp.collect (mutOpts ++ timerOpts) c = Dhcp.collect mutOpts c
  apply collect_append_ne
  intro p hp he
  simp only [timerOpts, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact h58 he.symm
  · exact h59 he.symm

theorem discover_requests (c : UInt8) : Dhcp.Examples.discoverMessage.requests c = false := by
  simp [Dhcp.Message.requests, Dhcp.Message.prl, Dhcp.Run.discover_opts.1]

/-- The only configuration parameters `fullMsg` carries are the timers. -/
theorem full_no_config (c : UInt8) (hc : Dhcp.isConfigParam c = true) (h58 : c ≠ 58)
    (h59 : c ≠ 59) : fullMsg.has c = false := by
  have h51 : c ≠ 51 := by rintro rfl; revert hc; decide
  have h53 : c ≠ 53 := by rintro rfl; revert hc; decide
  have h54 : c ≠ 54 := by rintro rfl; revert hc; decide
  have h56 : c ≠ 56 := by rintro rfl; revert hc; decide
  unfold Dhcp.Message.has
  rw [full_other c h58 h59]
  show (Dhcp.collect mutOpts c).isSome = false
  simp [Dhcp.collect, mutOpts, List.filter, beq_false_of_ne h51.symm, beq_false_of_ne h53.symm,
    beq_false_of_ne h54.symm, beq_false_of_ne h56.symm]

/-- `ServerParamsMust` with nothing selected. -/
theorem full_params (self : Dhcp.IPv4 → Prop) :
    Dhcp.ServerParamsMust self (fun _ => none) (.offer Dhcp.Examples.discoverMessage) fullMsg := by
  refine ⟨fun c hc _ hr => ?_, fun c v _ h => (by cases h), ?_⟩
  · rcases hr with ⟨h58, h59⟩ | hr
    · exact full_no_config c hc h58 h59
    · rw [show (Dhcp.ServerSend.offer Dhcp.Examples.discoverMessage).req =
        Dhcp.Examples.discoverMessage from rfl, discover_requests] at hr
      cases hr
  · intro m' _ _ _ _ _ _ _ _ _
    simp [Dhcp.carried]

/-- The server's own address in the settings of `sample`. -/
theorem self_config : (srvSelf sample.settings) 0xC0A80001 :=
  ⟨pool, by simp [sample, settings], congrArg (UInt32.ofNat ·.val) (DhcpAddress.num_addr _)⟩

theorem full_send_must :
    Dhcp.ServerSendMust (srvSelf sample.settings) (.offer Dhcp.Examples.discoverMessage) fullMsg :=
      by
  have hsid : fullMsg.serverId = some 0xC0A80001 := by decide +kernel
  refine ⟨by decide +kernel, rfl, rfl, ⟨rfl, rfl, rfl, ⟨rfl, rfl, trivial, ⟨Or.inl rfl, rfl, rfl,
    ⟨rfl, by decide +kernel, ?_, ⟨?_, ⟨0xC0A80001, hsid, self_config⟩, by decide +kernel⟩⟩⟩⟩⟩⟩
  · intro c
    unfold Dhcp.serverOptionRule Dhcp.Req.mustHold
    split <;> decide +revert +kernel
  · intro id h
    change Dhcp.Examples.discoverMessage.opts 61 = some id at h
    rw [Dhcp.Run.discover_opts.2.2.1] at h
    cases h

theorem full_musts :
    Dhcp.ServerTimesMust fullMsg ∧
      Dhcp.ServerBytesMust (.offer Dhcp.Examples.discoverMessage) fullBytes ∧
      Dhcp.ServerOrderMust (.offer Dhcp.Examples.discoverMessage) fullMsg fullBytes ∧
      Dhcp.ServerAddressMust (.offer Dhcp.Examples.discoverMessage) fullMsg := by
  refine ⟨?_, ⟨fun rd hd h1 _ => ?_, ?_⟩, ?_, ?_⟩
  · have h51 : fullMsg.durationOpt 51 = some (.seconds 3600) := by decide +kernel
    have h58 : fullMsg.durationOpt 58 = some (.seconds 1800) := by decide +kernel
    have h59 : fullMsg.durationOpt 59 = some (.seconds 3150) := by decide +kernel
    unfold Dhcp.ServerTimesMust
    simp only [h51, h58, h59, Option.map_some, Option.getD_some]
    left
    decide
  · obtain ⟨rd', hd', hm, _⟩ := full_conforms
    rw [hd] at hd'
    cases hd'
    rw [hm] at h1
    exact absurd h1 (by decide +kernel)
  · have hl : fullBytes.length = 272 := by decide +kernel
    obtain ⟨_, _, _, h57⟩ := Dhcp.Run.discover_opts
    simp only [Dhcp.ServerSend.req, h57, hl, Dhcp.ipUdpHeaders]
    decide
  · intro l hl
    change Dhcp.Examples.discoverMessage.opts 55 = some l at hl
    rw [Dhcp.Run.discover_opts.1] at hl
    cases hl
  · simp only [Dhcp.ServerAddressMust]
    decide +kernel

/-- Both timers can be returned for the mutant's offer: `fullMsg` differs
from it only in its unrequested timers and meets every MUST. -/
theorem both_possible (want : UInt8 → Option Dhcp.Bytes) (hw : ∀ c, want c = none) :
    Dhcp.TimersBothPossible (srvSelf sample.settings) want (.offer Dhcp.Examples.discoverMessage)
      mutMsg := by
  have hw' : want = fun _ => none := funext hw
  subst hw'
  obtain ⟨ht, hb, ho, ha⟩ := full_musts
  refine ⟨fullMsg, fullBytes, rfl, ⟨Or.inl rfl, Or.inl rfl, ?_, ⟨?_, ?_, full_conforms,
    ⟨full_send_must, ht, full_params _, ⟨hb, ho, ha⟩⟩⟩⟩⟩
  · intro c _ hr
    rw [show (Dhcp.ServerSend.offer Dhcp.Examples.discoverMessage).req =
      Dhcp.Examples.discoverMessage from rfl, discover_requests] at hr
    cases hr
  · exact fun c h58 h59 => Or.inl (full_other c h58 h59)
  · intro c hc
    rcases hc with rfl | rfl <;> decide +kernel

/-! ## The selection: nothing for the example DHCPDISCOVER -/

theorem discover_type : Dhcp.Examples.discoverMessage.msgType = some .discover := rfl

/-- `sample` selects nothing for the example DHCPDISCOVER on the interface 0.0.0.0,
which no pool serves (a pool's subnet has its mask), from any binding with no
parameters. -/
theorem want_none (b : Option Dhcp.Binding) (hb : ∀ x, b = some x → ∀ c, x.params c = none)
    (c : UInt8) :
    DhcpServerChoice.wantOf config b (Dhcp.netOf Dhcp.Examples.discoverMessage 0)
      Dhcp.Examples.discoverMessage c = none := by
  have hmask : DhcpServerView.ip poolRow.network ≠
      DhcpServerView.subnetOf [poolRow] (Dhcp.netOf Dhcp.Examples.discoverMessage 0) := by
    decide +kernel
  unfold DhcpServerChoice.wantOf
  simp only [discover_requests, Bool.false_eq_true, ↓reduceIte]
  unfold Dhcp.ServerConfig.later
  have h60 := Dhcp.Run.discover_opts.2.1
  cases b with
  | none =>
    simp [DhcpServerView.specCfg, config, h60, hmask]
  | some x =>
    simp [Dhcp.Binding.param, hb x rfl c, DhcpServerView.specCfg, config, h60, hmask]

/-! ## The mutant -/

theorem mut_length : mutBytes.length = 260 := by decide +kernel

/-- The offer as translated octets. -/
def mutWire : Slice U8 :=
  DhcpEngineCheck.sl (mutBytes.map fun x => ⟨x.toBitVec⟩)
    (by simp only [List.length_map, mut_length]; decide)

theorem mut_octets :
    List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) (mutWire.val.take (260#usize).val) =
      mutBytes := by
  have hl : (260#usize).val = (mutBytes.map fun x => (⟨x.toBitVec⟩ : U8)).length := by
    simp [mut_length]
  rw [hl]
  simp only [mutWire, DhcpEngineCheck.sl_val, List.take_length, List.map_map]
  conv_rhs => rw [← List.map_id mutBytes]
  apply List.map_congr_left
  intro x _
  rfl

/-- The mutant: a `receive` that answers every datagram with the offer
without timers, changing nothing. -/
def mutReceive (_inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.Server M B O D Pl J Po Va Pa Cl Cs Su)
    (_payload : Slice U8) (_iface : core.net.ip_addr.Ipv4Addr) (_out : Slice U8) :
    Result (server.Outcome × server.Server M B O D Pl J Po Va Pa Cl Cs Su × Slice U8) :=
  ok (.Reply 260#usize DhcpServerSendCheck.dest0, s, mutWire)

/-- The first step of a run's `ServerRunTimersBoth`. -/
theorem run_head (self : Dhcp.IPv4 → Prop) (scfg : Dhcp.ServerConfig) (r : Dhcp.ServerRunStep)
    (tr : List Dhcp.ServerRunStep) (h : Dhcp.ServerRunTimersBoth self scfg (r :: tr)) :
    match r.ev with
    | .recv rxIface req (some x) =>
      ∀ want, scfg.SelectOk
          (match x.1 with
           | .ackInform _ => none
           | _ => r.db.binding (scfg.key req rxIface))
          (Dhcp.netOf req rxIface) req want →
        Dhcp.TimersBothPossible self want x.1 x.2.1 →
        match x.1 with
        | .offer _ | .ackRequest _ => Dhcp.TimersBoth x.2.1
        | _ => True
    | _ => True :=
  h 0 (by simp)

/-- RFC 2131 section 4.4.5: a server whose offers carry no T1 and no T2,
where an offer with both meets every MUST, breaks the statement on the
one-call run from `s0`. -/
theorem refutes_timers : ¬ (srvBothRfc @mutReceive) := by
  intro h
  have hrun := h mem lawful sample ⟨1000000#u64⟩ arenas s0 build_ok 1
    (fun _ => s0) (fun _ => false) (fun _ => ⟨0#u64⟩) (fun _ => false)
    (fun _ => Slice.new U8) (fun _ => DhcpAddress.unspecified) (fun _ => Slice.new U8)
    (fun _ => .Reply 260#usize DhcpServerSendCheck.dest0) (fun _ => mutWire) rfl
    (by intro i _; simp [mutReceive])
  have h0 := run_head _ _ _ _ hrun
  have iface : core.num.U32.from_be_bytes DhcpAddress.unspecified.octets = 0#u32 :=
    DhcpAddress.num_addr 0#u32
  simp only [iface, mut_octets, mut_decode, Slice.new_val, List.map_nil, decode_nil] at h0
  have h1 := h0 _ (selects _ _ _)
  have h2 := h1 (both_possible _ (want_none _ (by
    intro x hx c
    simp only [discover_type] at hx
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hx
    have hm : b ∈ s0.state.bindings.val := List.mem_of_mem_take (List.mem_of_find?_eq_some hb)
    rw [holds.bindings, List.mem_singleton] at hm
    subst hm
    have h0 : row0.params.count.val = 0 := by simp [row0, server.Params.EMPTY]
    simp only [h0, List.take_zero, List.find?_nil, Option.map_none])))
  have h3 : Dhcp.TimersBoth mutMsg := h2
  have h58 := h3.1
  revert h58
  decide +kernel

end DhcpServerBothCheck
