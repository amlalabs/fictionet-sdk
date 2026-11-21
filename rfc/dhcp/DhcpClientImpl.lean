import DhcpRun
import DhcpClientProofs

/-!
# A total client meets `ClientImplOk`

`ClientImplOk` asks for a client step function that, from a fixed initial
state, has a correct first step on every random source, and answers every
event some correct step answers with a correct step. This file exhibits one.

* The first step exists on every random source (`first_step_ok`): the client
  of `DhcpRun` starts and broadcasts a DHCPDISCOVER whose 'xid' is the random
  word the source draws for it (§4.1, §4.4.1), with its octets
  (`discoverWith_conforms`) and addressing; the step meets every client rule.
  This is the part of `ClientImplOk` that is not given by the contract's own
  premise: it needs a DHCPDISCOVER that conforms for each of the 2^32 'xid's.
* `implStep` answers an event with a correct step whenever one exists. It
  picks one by choice; it is a model that shows the contract can be met, not
  an implementation. What it does is fixed by the rules: on a start it sends
  a DHCPDISCOVER (`implStep_boot_sends`), at T1 a DHCPREQUEST to its leasing
  server, and so on, because those are the only correct steps
  (`DhcpClientProofs`).
* `implStep_ok` proves `ClientImplOk` with the strategy `pol` and 'xid' map
  `id` of `DhcpRun`, which meet the randomness MUSTs (`pol_random`).
-/

namespace Dhcp

namespace Run

open Examples

/-- The four octets of an 'xid', most significant first (RFC 2132 §2:
"network byte-order"). -/
def xidOctets (w : UInt32) : Bytes :=
  [UInt8.ofNat (w.toNat / 16777216), UInt8.ofNat (w.toNat / 65536), UInt8.ofNat (w.toNat / 256),
    UInt8.ofNat w.toNat]

/-- The octets of `discover` with 'xid' octets `a b c d`. -/
def discoverBytes (a b c d : UInt8) : Bytes :=
  [1, 1, 6, 0, a, b, c, d, 0, 0, 128, 0] ++ List.replicate 16 0 ++
    [2, 0, 0, 0, 0, 1] ++ List.replicate 10 0 ++ List.replicate 192 0 ++ cookie ++ [53, 1, 1, 255]

/-- The octets of `discover` with 'xid' `w`. -/
def discoverWith (w : UInt32) : Bytes :=
  discoverBytes (UInt8.ofNat (w.toNat / 16777216)) (UInt8.ofNat (w.toNat / 65536))
    (UInt8.ofNat (w.toNat / 256)) (UInt8.ofNat w.toNat)

/-- `discoverMessage` with 'xid' `w`. -/
def discoverMsg (w : UInt32) : Message := { discoverMessage with xid := w }

theorem be32_xidOctets (w : UInt32) :
    be32 (UInt8.ofNat (w.toNat / 16777216)) (UInt8.ofNat (w.toNat / 65536))
      (UInt8.ofNat (w.toNat / 256)) (UInt8.ofNat w.toNat) = w := by
  apply UInt32.toNat.inj
  have hw := w.toNat_lt
  have e : ∀ x : UInt8, (show Wire.Byte from ⟨x.toBitVec⟩).val = x.toNat := fun _ => rfl
  have e2 : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => by
    simp
  simp only [be32, Wire.beNat, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, e,
    e2, UInt32.toNat_ofNat']
  omega

set_option maxRecDepth 8192 in
/-- The DHCPDISCOVER conforms whatever its 'xid' octets. Every octet `decode`
reads other than the 'xid' is rewritten to its value first, so the octets
`a b c d` are read only for the 'xid'. -/
theorem discoverBytes_conforms (a b c d : UInt8) :
    Conforms (discoverBytes a b c d) { discoverMessage with xid := be32 a b c d } := by
  refine ⟨⟨{ discoverMessage with xid := word32 (discoverBytes a b c d) 4 }, [(53, [1])], []⟩,
    ?_, rfl, rfl⟩
  have hl : (discoverBytes a b c d).length = 244 := rfl
  have b0 : byteAt (discoverBytes a b c d) 0 = 1 := rfl
  have b1 : byteAt (discoverBytes a b c d) 1 = 1 := rfl
  have b2 : byteAt (discoverBytes a b c d) 2 = 6 := rfl
  have b3 : byteAt (discoverBytes a b c d) 3 = 0 := rfl
  have b8 : byteAt (discoverBytes a b c d) 8 = 0 := rfl
  have b9 : byteAt (discoverBytes a b c d) 9 = 0 := rfl
  have b10 : byteAt (discoverBytes a b c d) 10 = 128 := rfl
  have b11 : byteAt (discoverBytes a b c d) 11 = 0 := rfl
  have w12 : word32 (discoverBytes a b c d) 12 = word32 discover 12 := rfl
  have w16 : word32 (discoverBytes a b c d) 16 = word32 discover 16 := rfl
  have w20 : word32 (discoverBytes a b c d) 20 = word32 discover 20 := rfl
  have w24 : word32 (discoverBytes a b c d) 24 = word32 discover 24 := rfl
  have sc : slice (discoverBytes a b c d) optionsOffset 4 = cookie := rfl
  have h1 : (discoverBytes a b c d).drop (optionsOffset + 4) = [53, 1, 1, 255] := rfl
  have h2 : slice (discoverBytes a b c d) fileOffset 128 = slice discover fileOffset 128 := rfl
  have h3 : slice (discoverBytes a b c d) snameOffset 64 = slice discover snameOffset 64 := rfl
  have h4 : slice (discoverBytes a b c d) 28 16 = slice discover 28 16 := rfl
  unfold decode
  simp only [hl, b0, b1, b2, b3, b8, b9, b10, b11, w12, w16, w20, w24, sc, h1, h2, h3, h4]
  generalize word32 (discoverBytes a b c d) 4 = x
  with_unfolding_all rfl

theorem discoverWith_conforms (w : UInt32) : Conforms (discoverWith w) (discoverMsg w) := by
  have h := discoverBytes_conforms (UInt8.ofNat (w.toNat / 16777216))
    (UInt8.ofNat (w.toNat / 65536)) (UInt8.ofNat (w.toNat / 256)) (UInt8.ofNat w.toNat)
  rw [be32_xidOctets] at h
  exact h

theorem discoverWith_length (w : UInt32) : (discoverWith w).length = discover.length := rfl

/-- The state after the start with 'xid' `w`. -/
def s1With (w : UInt32) : ClientState :=
  { s0 with
    phase := .selecting, xid := (discoverMsg w).xid, sentAt := 0, processStartedAt := 0,
    discoverSecs := (discoverMsg w).secs, discoverDst := limitedBroadcast, offers := [],
    chosen := none, lease := none, remembered := none, informAddr := none, unicastLeft := 0,
    lastDst := limitedBroadcast, broadcastTried := limitedBroadcast == limitedBroadcast }

theorem discover_send_must (w : UInt32) :
    ClientSendMust 1 [2, 0, 0, 0, 0, 1] (.discover limitedBroadcast) (discoverMsg w) := by
  have h := (step0.2.2.2.2 _ (List.mem_singleton_self _)).1
  exact h

/-- The start with 'xid' `w` is a correct step: it sends the DHCPDISCOVER,
broadcast from 0.0.0.0 (§4.4.1). -/
theorem startStep_ok (w : UInt32) :
    ClientStepOk 1 [2, 0, 0, 0, 0, 1] none s0 (.boot none 0) (s1With w)
      [(.discover limitedBroadcast, discoverMsg w, discoverWith w, bcastDest)] := by
  refine ⟨ClientStep.discover s0 0 limitedBroadcast 0 (discoverMsg w), ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro l x hu; simp [ClientState.usesAddress, s0] at hu
  · exact ⟨fun _ _ hp => (by cases hp), fun _ _ hp => (by cases hp)⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    obtain ⟨_, _, hdest, hsize, h61, hdst, _⟩ := step0.2.2.2.2 _ (List.mem_singleton_self _)
    refine ⟨discover_send_must w, discoverWith_conforms w, hdest, ?_, h61, hdst, Or.inl rfl⟩
    unfold DatagramSizeOk
    rw [discoverWith_length]
    exact hsize

/-- The first step of the client on source `src`. -/
def firstStep (src : RandomSource) : ClientRunStep :=
  { s := s0, e := .boot none 0, s' := s1With (src.xid 0),
    out := [(.discover limitedBroadcast, discoverMsg (src.xid 0), discoverWith (src.xid 0),
      bcastDest)] }

theorem ctx_nil : clientRetryContext [] = none := rfl

/-- On every random source the client has a correct first step from `s0`: it
starts and broadcasts a DHCPDISCOVER with the 'xid' drawn for it. -/
theorem first_step_ok (src : RandomSource) :
    ClientPrefixOk 1 [2, 0, 0, 0, 0, 1] none s0 src pol id [firstStep src] := by
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr; rfl
  · intro r hr
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    exact ⟨rfl, rfl, Or.inl rfl⟩
  · intro i hi; simp at hi
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact startStep_ok (src.xid 0)
  · intro i j hij hi hj
    have hl : ([firstStep src].flatMap fun r => r.out.map fun x => x.2.1).length = 1 := rfl
    omega
  · intro i hi; simp at hi
  · intro i hi
    obtain rfl : i = 0 := by simp at hi; omega
    intro x hx _
    simp only [firstStep, List.getElem_cons_zero, List.mem_singleton] at hx
    subst hx
    exact Or.inl rfl
  · intro i hi
    obtain rfl : i = 0 := by simp at hi; omega
    unfold ClientRetryDeadlineMust
    rw [List.take_zero, ctx_nil]
    trivial

/-- In a correct prefix the last step starts where the steps before it ended,
or at the initial state. -/
theorem prefix_last_state {htype : UInt8} {hw : Bytes} {known : Option IPv4}
    {initial : ClientState} {src : RandomSource} {pol : Backoff} {xidOf : UInt32 → UInt32}
    {pre : List ClientRunStep} {r : ClientRunStep}
    (h : ClientPrefixOk htype hw known initial src pol xidOf (pre ++ [r])) :
    r.s = ((pre.getLast?).map (·.s')).getD initial := by
  rcases List.eq_nil_or_concat pre with hp | ⟨pre', p, hp⟩
  · subst hp
    exact h.1 r rfl
  · rw [List.concat_eq_append] at hp
    subst hp
    have hi : pre'.length + 1 < (pre' ++ [p] ++ [r]).length := by simp
    have := (h.2.2.1 pre'.length hi).1
    simp only [List.append_assoc, List.singleton_append] at this
    rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)] at this
    simp only [Nat.sub_self, List.getElem_cons_zero, Nat.add_sub_cancel_left,
      List.getElem_cons_succ] at this
    rw [List.getLast?_concat]
    exact this.symm

/-- A step function that answers each event with a correct step when one
exists, chosen; otherwise it records the event with no change. -/
noncomputable def implStep (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (initial : ClientState) (src : RandomSource) (pre : List ClientRunStep)
    (e : ClientEvent) : ClientRunStep :=
  open Classical in
  if h : ∃ r, r.e = e ∧ ClientPrefixOk htype hw known initial src pol id (pre ++ [r]) then
    Classical.choose h
  else ⟨((pre.getLast?).map (·.s')).getD initial, e, ((pre.getLast?).map (·.s')).getD initial, []⟩

theorem implStep_spec {htype : UInt8} {hw : Bytes} {known : Option IPv4}
    {initial : ClientState} {src : RandomSource} {pre : List ClientRunStep} {e : ClientEvent}
    (h : ∃ r, r.e = e ∧ ClientPrefixOk htype hw known initial src pol id (pre ++ [r])) :
    (implStep htype hw known initial src pre e).e = e ∧
      ClientPrefixOk htype hw known initial src pol id
        (pre ++ [implStep htype hw known initial src pre e]) := by
  unfold implStep
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · contradiction

/-- `ClientImplOk` is met: from `s0`, with the strategy `pol` and 'xid' map
`id`, which meet the randomness MUSTs. -/
theorem implStep_ok :
    ClientImplOk 1 [2, 0, 0, 0, 0, 1] none s0 (implStep 1 [2, 0, 0, 0, 0, 1] none s0) := by
  refine ⟨rfl, Or.inl rfl, pol, id, pol_random, fun src => ⟨firstStep src, first_step_ok src⟩, ?_⟩
  intro src pre e _ hex
  obtain ⟨he, hok⟩ := implStep_spec hex
  exact ⟨he, prefix_last_state hok, hok⟩

/-- The model does the work the rules require: started from `s0` on any
source, it sends a DHCPDISCOVER. -/
theorem implStep_boot_sends (src : RandomSource) :
    ∃ dst m, (implStep 1 [2, 0, 0, 0, 0, 1] none s0 src [] (.boot none 0)).out.map
      (fun x => (x.1, x.2.1)) = [(.discover dst, m)] ∧ m.msgType = some .discover := by
  have hex : ∃ r, r.e = .boot none 0 ∧
      ClientPrefixOk 1 [2, 0, 0, 0, 0, 1] none s0 src pol id ([] ++ [r]) :=
    ⟨firstStep src, rfl, first_step_ok src⟩
  obtain ⟨he, hok⟩ := implStep_spec hex
  generalize implStep 1 [2, 0, 0, 0, 0, 1] none s0 src [] (.boot none 0) = r at he hok
  have hstep := hok.2.2.2.1 r (by simp)
  rw [he] at hstep
  obtain ⟨hcs, _, _, _, hsend⟩ := hstep
  obtain ⟨dst, m, hout⟩ := boot_sends hcs
  refine ⟨dst, m, hout, ?_⟩
  obtain ⟨x, hx, hxm⟩ := List.mem_map.1 (hout ▸ List.mem_singleton_self _ :
    ((ClientSend.discover dst, m) ∈ r.out.map (fun x => (x.1, x.2.1))))
  have hm := (hsend x hx).1.2.2.2.2.2.2.2.2.2.2.1
  simp only [Prod.mk.injEq] at hxm
  rw [hxm.1, hxm.2] at hm
  exact hm

#print axioms be32_xidOctets
#print axioms discoverWith_conforms
#print axioms first_step_ok
#print axioms prefix_last_state
#print axioms implStep_ok
#print axioms implStep_boot_sends

end Run

end Dhcp
