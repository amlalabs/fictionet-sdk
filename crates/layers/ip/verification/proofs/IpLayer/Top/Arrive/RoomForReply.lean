import IpLayer.Top.Rfc.ArrivalPre
import IpLayer.Step.ArriveCall
import LayerRfc.OtherRuns

/-! # A full ring keeps no message too long for its path when a request in fragments goes unanswered

`arrive_makes_room`: a fragment that arrives may complete a request for a reply. When the reply finds no
place in the ring of owed messages, the message at the ring's head fits its path at that time. So a
host that leaves the reply out and keeps a longer message at the head does not do what is stated here.

It is about IP without static routes, as `ip_meets_rfc` is.

That a message longer than its path is not sent is RFC 8201 4. That it is dropped when a reply
needs its place is **ours**. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- `packet`, which the rules read as `input`, is no whole ICMP message, and an IPv6 packet has no error to report
itself. This holds of every sound fragment. -/
def NoWholeMessage (hc : HostConfig) (packet : fictionet_interface_packets.IpInput (Slice U8))
    (input : StackBoundary.IpInput (List UInt8)) : Prop :=
  match packet with
  | .Ipv4 p link => input = .ipv4 (wire p.val) (castOf link) ∧ ¬ Whole4 (wire p.val)
  | .Ipv6 p group => input = .ipv6 (wire p.val) group ∧ (¬ ∃ position, Accepted6 hc (wire p.val) 58 position) ∧
      ¬ ∃ e, Ipv6HasError (protocolConfig6 hc) (wire p.val) e
  | .Failure _ => False

/-- The event leaves out a reply that a packet or a reassembly asks for: it drops the reassembly, it names a reply to an ICMPv6 Echo
Request that is then not owed, or the memory refused the reply its octets. -/
def LeavesUnanswered : Whole.Ev → Prop
  | .dropReasm4 _ | .dropReasm6 _ | .completeReasmIcmp6 _ _ _ _ _ (.reply _) []
  | .refused (.answer _) _ | .refused (.completed _) _ => True
  | _ => False

/-- What the rules do from `q` when `input` arrives at `t` and nothing is handed up: the events `log`, then `ev`, to `q'`.
They take the packet once, and no event but the last leaves a request unanswered. If the last one drops a reassembly only
because the ring is full (`RingRefuses`), the message at the head of what is still owed is no longer than its path
allows by the estimates that count at `t`. -/
structure TakesWithRoom (H : Whole.Hosts) (hc : HostConfig) (expiry : U64) (t : Nat)
    (input : StackBoundary.IpInput (List UInt8)) (q : Whole.State) (log : List Whole.Ev)
    (before : Whole.State) (ev : Whole.Ev) (q' : Whole.State) : Prop where
  runs : Machines.Rfc.Runs (· = q) (Whole.HostStep H ipChoices) log before
  last : Whole.HostStep H ipChoices before ev q'
  taken : (log ++ [ev]).flatMap (Whole.whole H ipChoices).below = [.input input]
  /-- No layer above calls in between, nothing is handed up and nothing is sent. -/
  above : (log ++ [ev]).flatMap (Whole.whole H ipChoices).above = []
  up : (log ++ [ev]).flatMap (Whole.whole H ipChoices).up = []
  down : (log ++ [ev]).flatMap (Whole.whole H ipChoices).down = []
  time : ∀ e ∈ log ++ [ev], ∀ at_, (Whole.whole H ipChoices).time e = some at_ → at_ = t
  once : ∀ e ∈ log, ¬ LeavesUnanswered e
  fits : RingRefuses hc before ev → ∀ f rest, q'.owed = f :: rest →
    outgrown (q'.cfg6 hc) (countingAt t expiry q').paths f = false

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem drops_of_refuses {hc : HostConfig} {q : Whole.State} {ev : Whole.Ev} (refused : RingRefuses hc q ev) :
    (∃ k, ev = .dropReasm4 k) ∨ ∃ k, ev = .dropReasm6 k := by
  cases ev with
  | dropReasm4 k => exact .inl ⟨k, rfl⟩
  | dropReasm6 k => exact .inr ⟨k, rfl⟩
  | _ => exact refused.elim

/-- An event that takes a packet leaves nothing unanswered, but where the memory refused the octets of a reply to a whole message. -/
private theorem answers_of_input {H : Whole.Hosts} {hc : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {x : Whole.Below}
    (step : IpStep mem hc q ev q') (taken : (Whole.whole H ipChoices).below ev = [x]) (part : ¬ controlOnly hc [] x) :
    ¬ LeavesUnanswered ev := by
  cases ev with
  | refused lost => cases lost <;> cases taken; exact absurd step.loses.2.1 part
  | _ => first | exact id | cases taken

/-- The event takes nothing from another layer, gives it nothing, happens at `t` and leaves no request unanswered. -/
private structure SilentAt (H : Whole.Hosts) (t : Nat) (e : Whole.Ev) : Prop where
  below : (Whole.whole H ipChoices).below e = []
  above : (Whole.whole H ipChoices).above e = []
  up : (Whole.whole H ipChoices).up e = []
  down : (Whole.whole H ipChoices).down e = []
  time : (Whole.whole H ipChoices).time e = some t
  answered : ¬ LeavesUnanswered e

private theorem silent_of_aged {H : Whole.Hosts} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
    {g6 : List U128} {t : Nat} {q1 qa : Whole.State} {ag : List Whole.Ev} (aged : SilentRun6 c e4 e6 g4 g6 t q1 ag qa) :
    ∀ e ∈ ag, SilentAt H t e := fun e inside => by
  obtain ⟨below, above, up, down, time, kind⟩ := aged.silent e inside
  exact {
    below, above, up, down, time
    answered := by rcases kind with ⟨_, _, rfl⟩ | ⟨⟨_, rfl⟩, _⟩ <;> exact id }

private theorem silent_of_turns {H : Whole.Hosts} {hc : HostConfig} {t : Nat} {q1 qn : Whole.State} {es : List Whole.Ev}
    {c : Config} {i i' : Whole.Ids4} (turns : Turns6 mem hc c t q1 i es qn i') : ∀ e ∈ es, SilentAt H t e := fun e inside => by
  rcases turns.events e inside with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
    exact { below := rfl, above := rfl, up := rfl, down := rfl, time := rfl, answered := id }

/-- No reassembly of `q` is finished. -/
private def Unfinished (q : Whole.State) : Prop := ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z

/-- With no reassembly finished, an event with nothing in or out ends none that asks for a reply, and finishes none. -/
private theorem unfinished_step {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev} {t : Nat}
    (none_ : Unfinished q) (step : Whole.HostStep H ipChoices q ev q')
    (below : (Whole.whole H ipChoices).below ev = []) (above : (Whole.whole H ipChoices).above ev = [])
    (down : (Whole.whole H ipChoices).down ev = []) (timed : (Whole.whole H ipChoices).time ev = some t) :
    ¬ LeavesUnanswered ev ∧ Unfinished q' := by
  have fewer {p : Key × Reassembly → Bool} (eq : q'.reasm = q.reasm.filter p) : Unfinished q' := fun e inside =>
    none_ e (List.mem_filter.mp (eq ▸ inside)).1
  have same (eq : q'.reasm = q.reasm) : Unfinished q' := fun e inside => none_ e (eq ▸ inside)
  obtain step | ⟨lost, _, rfl, loses⟩ := step.step_or_loses (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) below above)
  swap
  · refine ⟨?_, fun e inside => none_ e (IpLayerRuns.loses_reasm loses inside)⟩
    cases lost with
    | completed => obtain ⟨-, -, ⟨_, _, _, inside, finished, -⟩, -⟩ := loses; exact absurd ⟨_, _, finished⟩ (none_ _ inside)
    | handedBack => cases above
    | ended => exact id
    | answer => cases below
  cases ev
  case completeReasmIcmp4 => obtain ⟨facts⟩ := step_complete_reasm_icmp4_facts step; exact ⟨id, fewer (by rw [facts.state_eq])⟩
  case completeReasmIcmp6 =>
    obtain ⟨facts⟩ := step_complete_reasm_icmp6_facts step
    exact absurd ⟨_, _, facts.finished⟩ (none_ _ facts.mem)
  case completeReasmFrag6 =>
    obtain ⟨_, _, _, _, _, mem, _, _, _, finished, _⟩ := step
    exact absurd ⟨_, _, finished⟩ (none_ _ mem)
  case completeReasmReject6 => obtain ⟨facts⟩ := step_complete_reasm_reject6_facts step; exact ⟨id, fewer (by rw [facts.state_eq])⟩
  case expireReasm4 => obtain ⟨_, facts⟩ := step_expire_reasm4_facts step; exact ⟨id, fewer (by rw [facts.state_eq])⟩
  case expireReasm6 => obtain ⟨_, facts⟩ := step_expire_reasm6_facts step; exact ⟨id, fewer (by rw [facts.state_eq])⟩
  case outTooBig => obtain ⟨_, facts⟩ := step_out_too_big_facts step; exact ⟨id, same (by rw [facts.state_eq])⟩
  case raise => obtain ⟨_, _, rfl⟩ := step; exact ⟨id, same rfl⟩
  case forget => obtain ⟨_, _, rfl⟩ := step; exact ⟨id, same rfl⟩
  case age => obtain ⟨_, _, rfl⟩ := step; exact ⟨id, same rfl⟩
  case refused => exact step.elim
  all_goals first | (cases below; done) | (cases above; done) | (cases down; done) | cases timed

/-- The events before the packet leave no request unanswered. -/
private theorem unfinished_runs {H : Whole.Hosts} {t : Nat} {q q0 : Whole.State} {pre : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q) (Whole.HostStep H ipChoices) pre q0) (none_ : Unfinished q)
    (io : ∀ e ∈ pre, (Whole.whole H ipChoices).below e = [] ∧ (Whole.whole H ipChoices).above e = [] ∧
      (Whole.whole H ipChoices).up e = [] ∧ (Whole.whole H ipChoices).down e = [] ∧ (Whole.whole H ipChoices).time e = some t) :
    (∀ e ∈ pre, ¬ LeavesUnanswered e) ∧ Unfinished q0 := by
  induction runs with
  | nil start => subst start; exact ⟨fun _ no => (List.not_mem_nil no).elim, none_⟩
  | @snoc log _ _ ev _ last more =>
    obtain ⟨answered, before⟩ := more fun e inside => io e (List.mem_append_left _ inside)
    obtain ⟨below, above, _, down, timed⟩ := io ev (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨this, after⟩ := unfinished_step before last below above down timed
    exact ⟨fun e inside => (List.mem_append.mp inside).elim (answered e) fun i => List.mem_singleton.mp i ▸ this, after⟩

/-- The room made before a drop is what the state after it owes. -/
private theorem fits_after_drop {hc : HostConfig} {t : Nat} {expiry : U64} {q before q' : Whole.State} {ev : Whole.Ev}
    {drops : List StackBoundary.Frame} (step : IpStep mem hc before ev q')
    (room : RoomMade hc t expiry { before with owed := q.owed } drops before.owed (RingRefuses hc before ev))
    (refused : RingRefuses hc before ev) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame) (head : q'.owed = f :: rest) :
    outgrown (q'.cfg6 hc) (countingAt t expiry q').paths f = false := by
  have fits := room.stops (.inr refused) f rest
  have done : q'.owed = before.owed ∧ q'.cfg6 hc = before.cfg6 hc ∧ q'.paths = before.paths := by
    rcases drops_of_refuses refused with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨facts⟩ := step_drop_reasm4_facts step.kept
      rw [facts.state_eq]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨facts⟩ := step_drop_reasm6_facts step.kept
      rw [facts.state_eq]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨owed, cfg, paths⟩ := done
  have within := fits (owed.symm.trans head)
  unfold outgrown
  rw [cfg, show (countingAt t expiry q').paths = (countingAt t expiry before).paths by unfold countingAt; rw [paths]]
  cases six : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) with
  | false => rfl
  | true => exact decide_eq_false (Nat.not_lt.mpr (within six))

private theorem runs_lossy {cfg : HostConfig} {es : List Whole.Ev} {q q' : Whole.State}
    (steps : Machines.Rfc.Runs (· = q) (Whole.Step cfg ipChoices) es q') :
    Machines.Rfc.Runs (· = q) (IpStep mem cfg) es q' := by
  induction steps with
  | nil same => exact .nil same
  | snoc _ step more => exact .snoc more (.inl step)

/-- Steps of the host that hold none of the events that change it are steps of the host rules from any start. -/
private theorem hostRuns_append {H : Whole.Hosts} {cfg : HostConfig} {P : Whole.State → Prop}
    {l es : List Whole.Ev} {q q' : Whole.State}
    (before : Machines.Rfc.Runs P (Whole.HostStep H ipChoices) l q) (host : HostIs mem H q cfg)
    (steps : Machines.Rfc.Runs (· = q) (IpStep mem cfg) es q')
    (ordinary : ∀ e ∈ es, ¬ e.Reconfig) (quiet : ∀ e ∈ es, ¬ e.SetsHost) :
    Machines.Rfc.Runs P (Whole.HostStep H ipChoices) (l ++ es) q' ∧ HostIs mem H q' cfg := by
  induction steps with
  | nil same => subst same; simpa using And.intro before host
  | @snoc es0 q0 q1 e _ step more =>
    obtain ⟨runs, here⟩ := more (fun e' i => ordinary e' (List.mem_append_left _ i))
      (fun e' i => quiet e' (List.mem_append_left _ i))
    have last := List.mem_append_right es0 (List.mem_singleton_self e)
    rw [← List.append_assoc]
    exact ⟨.snoc runs (LossyStep.host (here.now.symm ▸ step) here.grows (ordinary e last)), here.lossy step (quiet e last)⟩

/-- The events before an arrival run by the host rules. -/
private theorem hostRuns_before {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts} {c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {pre : List Whole.Ev}
    (before : IpLayerExpire.ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre) (late : s.host.now.val ≤ t)
    (host : HostIs mem H q (hostOf c e4 e6 g4 g6)) :
    Machines.Rfc.Runs (· = q) (Whole.HostStep H ipChoices) pre q0 ∧ HostIs mem H q0 (hostOf c e4 e6 g4 g6) := by
  obtain ⟨steps, io, -⟩ := steps_before_arrival before late
  exact hostRuns_append (P := (· = q)) (.nil rfl) host steps.runs
    (fun e i => Whole.not_reconfig_of_below_nil (io e i).1 (io e i).2.1)
    (fun e i => Whole.not_setsHost_of_above_nil (io e i).2.1)

/-- **When a fragment that arrives leaves a request unanswered for want of a place, no message at the head of the
ring is too long for its path.** `rel` holds of IP in every state that `ip_meets_rfc` reaches. That is IP without static
routes, with or without a default gateway: `rel` says that IP holds no static route, and nothing is said here of a host that does. -/
theorem arrive_makes_room {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts} {c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (rel : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) ip l h q)
    {now : U64} {packet : fictionet_interface_packets.IpInput (Slice U8)}
    {input : StackBoundary.IpInput (List UInt8)} (fragment : NoWholeMessage (hostOf c e4 e6 g4 g6) packet input)
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
      mem).arrive ip now (.Packet packet) = ok (.Done, ip')) :
    ∃ log before ev q', TakesWithRoom H (hostOf c e4 e6 g4 g6) c.path_mtu_expiry_ms.2
        ((Whole.whole H ipChoices).clock l now) input q log before ev q' ∧
      IpLayerSend.IpInv mem c e4 e6 g4 g6 ip' q' := by
  have hinv := rel.inv
  have hrun := rel.runsInit
  have hclk : (Whole.whole H ipChoices).clock l now = max (min now.val (U64.max - 1)) ip.host.now.val := by
    refine (Machines.Calls.withRuns_clock (r := Whole.whole H ipChoices) (allowed := (Whole.wholeAnyIds4 H ipChoices).Allowed)
      (finished := (Whole.wholeAnyIds4 H ipChoices).Finished) (control := (Whole.wholeAnyIds4 H ipChoices).controlOnly) l now).symm.trans ?_
    change (Whole.wholeAnyIds4 H ipChoices).clock l now = _
    simp only [Machines.Rfc.clock, Machines.callTime, rel.now_eq]
  have hbelow := hinv.nowBelowMax
  have late := hclk ▸ Nat.le_max_right (min now.val (U64.max - 1)) ip.host.now.val
  have unfinished : Unfinished q := hinv.unfinished hrun
  generalize (Whole.whole H ipChoices).clock l now = t at hclk late ⊢
  have part : ¬ controlOnly (hostOf c e4 e6 g4 g6) [] (.input input) := by
    cases packet with
    | Ipv4 => obtain ⟨rfl, fragment⟩ := fragment; exact fun control => fragment control.1
    | Ipv6 => obtain ⟨rfl, fragment⟩ := fragment; exact not_or.mpr fragment
    | Failure => exact fragment.elim
  -- The events `pre`, the packet's own `ev`, and what comes after it.
  have joined {pre ag : List Whole.Ev} {q0 q1 qa q2 : Whole.State} {ev ev2 : Whole.Ev}
      (hpre : Machines.Rfc.Runs (· = q) (Whole.HostStep H ipChoices) pre q0) (host0 : HostIs mem H q0 (hostOf c e4 e6 g4 g6))
      (preIo : ∀ e ∈ pre, (Whole.whole H ipChoices).below e = [] ∧ (Whole.whole H ipChoices).above e = [] ∧
        (Whole.whole H ipChoices).up e = [] ∧ (Whole.whole H ipChoices).down e = [] ∧ (Whole.whole H ipChoices).time e = some t)
      (step : IpStep mem (hostOf c e4 e6 g4 g6) q0 ev q1)
      (hbel : (Whole.whole H ipChoices).below ev = [.input input])
      (habv : (Whole.whole H ipChoices).above ev = []) (hup : (Whole.whole H ipChoices).up ev = [])
      (hdown : (Whole.whole H ipChoices).down ev = [])
      (htm : (Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some t)
      (middle : Machines.Rfc.Runs (· = q1) (IpStep mem (hostOf c e4 e6 g4 g6)) ag qa)
      (silent : ∀ e ∈ ag, SilentAt H t e)
      (step2 : IpStep mem (hostOf c e4 e6 g4 g6) qa ev2 q2)
      (hbel2 : (Whole.whole H ipChoices).below ev2 = []) (habv2 : (Whole.whole H ipChoices).above ev2 = [])
      (hup2 : (Whole.whole H ipChoices).up ev2 = []) (hdown2 : (Whole.whole H ipChoices).down ev2 = [])
      (htm2 : (Whole.whole H ipChoices).time ev2 = none ∨ (Whole.whole H ipChoices).time ev2 = some t)
      (fits : RingRefuses (hostOf c e4 e6 g4 g6) qa ev2 → ∀ f rest, q2.owed = f :: rest →
        outgrown (q2.cfg6 (hostOf c e4 e6 g4 g6)) (countingAt t c.path_mtu_expiry_ms.2 q2).paths f = false) :
      TakesWithRoom H (hostOf c e4 e6 g4 g6) c.path_mtu_expiry_ms.2 t input q (pre ++ [ev] ++ ag) qa ev2 q2 := by
    obtain ⟨run1, host1⟩ := hostRuns_append hpre host0 (.snoc (.nil rfl) step)
      (fun e i => List.mem_singleton.mp i ▸ Whole.not_reconfig_of_below_input (H := H) (ch := ipChoices) hbel)
      (fun e i => List.mem_singleton.mp i ▸ Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) habv)
    obtain ⟨runA, hostA⟩ := hostRuns_append run1 host1 middle
      (fun e inside => Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) (silent e inside).below (silent e inside).above)
      (fun e inside => Whole.not_setsHost_of_above_nil (H := H) (ch := ipChoices) (silent e inside).above)
    have preBelow : pre.flatMap (Whole.whole H ipChoices).below = [] := List.flatMap_eq_nil_iff.mpr fun e i => (preIo e i).1
    have preAbove : pre.flatMap (Whole.whole H ipChoices).above = [] := List.flatMap_eq_nil_iff.mpr fun e i => (preIo e i).2.1
    have preUp : pre.flatMap (Whole.whole H ipChoices).up = [] := List.flatMap_eq_nil_iff.mpr fun e i => (preIo e i).2.2.1
    have preDown : pre.flatMap (Whole.whole H ipChoices).down = [] := List.flatMap_eq_nil_iff.mpr fun e i => (preIo e i).2.2.2.1
    have agBelow : ag.flatMap (Whole.whole H ipChoices).below = [] := List.flatMap_eq_nil_iff.mpr fun e i => (silent e i).below
    have agAbove : ag.flatMap (Whole.whole H ipChoices).above = [] := List.flatMap_eq_nil_iff.mpr fun e i => (silent e i).above
    have agDown : ag.flatMap (Whole.whole H ipChoices).down = [] := List.flatMap_eq_nil_iff.mpr fun e i => (silent e i).down
    have agUp : ag.flatMap (Whole.whole H ipChoices).up = [] := List.flatMap_eq_nil_iff.mpr fun e i => (silent e i).up
    have agTime (e : Whole.Ev) (i : e ∈ ag) : (Whole.whole H ipChoices).time e = some t := (silent e i).time
    exact {
      runs := runA
      last := LossyStep.host (hostA.now.symm ▸ step2) hostA.grows (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) hbel2 habv2)
      taken := by simp [preBelow, agBelow, hbel, hbel2]
      above := by simp [preAbove, agAbove, habv, habv2]
      up := by simp [preUp, agUp, hup, hup2]
      down := by simp [preDown, agDown, hdown, hdown2]
      time := fun e inside at_ timed => by
        simp only [List.mem_append, List.mem_singleton] at inside
        rcases inside with ((i | rfl) | i) | rfl
        · exact (Option.some.inj ((preIo e i).2.2.2.2.symm.trans timed)).symm
        · rcases htm with none_ | some_
          · rw [none_] at timed; cases timed
          · exact (Option.some.inj (some_.symm.trans timed)).symm
        · exact (Option.some.inj ((agTime e i).symm.trans timed)).symm
        · rcases htm2 with none_ | some_
          · rw [none_] at timed; cases timed
          · exact (Option.some.inj (some_.symm.trans timed)).symm
      once := fun e inside => by
        simp only [List.mem_append, List.mem_singleton] at inside
        rcases inside with (i | rfl) | i
        · exact (unfinished_runs hpre unfinished preIo).1 e i
        · exact answers_of_input step hbel part
        · exact (silent e i).answered
      fits := fits }
  -- The packet's own event is the last.
  have alone {pre : List Whole.Ev} {q0 q1 : Whole.State} {ev : Whole.Ev}
      (hpre : Machines.Rfc.Runs (· = q) (Whole.HostStep H ipChoices) pre q0) (host0 : HostIs mem H q0 (hostOf c e4 e6 g4 g6))
      (preIo : ∀ e ∈ pre, (Whole.whole H ipChoices).below e = [] ∧ (Whole.whole H ipChoices).above e = [] ∧
        (Whole.whole H ipChoices).up e = [] ∧ (Whole.whole H ipChoices).down e = [] ∧ (Whole.whole H ipChoices).time e = some t)
      (step : IpStep mem (hostOf c e4 e6 g4 g6) q0 ev q1)
      (hbel : (Whole.whole H ipChoices).below ev = [.input input]) (habv : (Whole.whole H ipChoices).above ev = [])
      (hup : (Whole.whole H ipChoices).up ev = []) (hdown : (Whole.whole H ipChoices).down ev = [])
      (htm : (Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some t) :
      TakesWithRoom H (hostOf c e4 e6 g4 g6) c.path_mtu_expiry_ms.2 t input q pre q0 ev q1 := {
    runs := hpre
    last := LossyStep.host (host0.now.symm ▸ step) host0.grows (Whole.not_reconfig_of_below_input (H := H) (ch := ipChoices) hbel)
    taken := by simp [List.flatMap_eq_nil_iff.mpr fun e i => (preIo e i).1, hbel]
    above := by simp [List.flatMap_eq_nil_iff.mpr fun e i => (preIo e i).2.1, habv]
    up := by simp [List.flatMap_eq_nil_iff.mpr fun e i => (preIo e i).2.2.1, hup]
    down := by simp [List.flatMap_eq_nil_iff.mpr fun e i => (preIo e i).2.2.2.1, hdown]
    time := fun e inside at_ timed => by
      rcases List.mem_append.mp inside with i | i
      · exact (Option.some.inj ((preIo e i).2.2.2.2.symm.trans timed)).symm
      · obtain rfl := List.mem_singleton.mp i
        rcases htm with none_ | some_
        · rw [none_] at timed; cases timed
        · exact (Option.some.inj (some_.symm.trans timed)).symm
    once := (unfinished_runs hpre unfinished preIo).1
    fits := fun refused => by rcases drops_of_refuses refused with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hbel }
  cases packet with
  | Failure _ => exact fragment.elim
  | Ipv4 p link =>
    obtain ⟨rfl, fragment⟩ := fragment
    obtain ⟨a, s', post⟩ := v4_arrive_spec mem c e4 e6 g4 g6 ip q hinv rel.v6_entries (hinv.unfinished hrun) (Machines.callNow now) t
      (by rw [hclk, Machines.callNow_val]) (by omega) link p
    have same := post.run.symm.trans ((arrive_ipv4 hinv.routes4Empty now p link).symm.trans run)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj same)
    obtain ⟨s1, q0, pre, after⟩ := post.after_pre
    obtain ⟨hpre, host0⟩ := hostRuns_before after.arrival_pre late rel.host
    have io := (steps_before_arrival after.arrival_pre late).2.1
    rcases after.outcome with ⟨-, -, control, -⟩ | ⟨ev, q1, _, step, -, hbel, habv, hdown, htm, body⟩
    · exact absurd (control .unicast).1 fragment
    · rcases body with ⟨-, hup, ⟨inv', -, -⟩ |
          ⟨_, qa, ev2, q2, -, aged, step2, -, hbel2, habv2, hup2, hdown2, htm2, inv2, -, -, -⟩⟩ |
        ⟨_, _, no, _⟩ | ⟨no, _⟩
      · exact ⟨pre, q0, ev, q1, alone hpre host0 io step hbel habv hup hdown (htm.imp (·.1) (·.1)), inv'⟩
      · obtain ⟨_, room⟩ := aged.room
        exact ⟨_, _, ev2, q2,
          joined hpre host0 io step hbel habv hup hdown (htm.imp (·.1) (·.1)) (runs_lossy aged.runs) (silent_of_aged aged.toSilentRun6) step2 hbel2 habv2
            hup2 hdown2 htm2 (fits_after_drop step2 room), inv2⟩
      · cases no
      · cases no
  | Ipv6 p group =>
    obtain ⟨rfl, fragment⟩ := fragment
    let link : fictionet_interface_packets.LinkCast := if group then .Multicast else .Unicast
    have castIs : (link != .Unicast) = group := by dsimp only [link]; cases group <;> simp [bne]
    obtain ⟨a, s', ran, -, body⟩ := v6_arrive_spec mem c e4 e6 g4 g6 ip q hinv rel.v6_entries (hinv.unfinished hrun)
      (Machines.callNow now) t (by rw [hclk, Machines.callNow_val]) (by omega) link p
    have same := ran.symm.trans ((arrive_ipv6 hinv.routes6Empty now p group).symm.trans run)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj same)
    obtain ⟨s1, q0, pre, before, -, -, -, body⟩ := body
    rcases body with ⟨-, -, -, whole⟩ | ⟨ev, q1, step, hbel, habv, hdown, htm, body⟩
    · exact (whole.elim fragment.1 fragment.2).elim
    · obtain ⟨hpre, host0⟩ := hostRuns_before before late rel.host
      have io := (steps_before_arrival before late).2.1
      rw [castIs] at hbel
      rcases body with ⟨hup, ⟨-, inv', -, -⟩ | ⟨-, _, -, es, qn, turns, ends⟩⟩ | ⟨_, _, no, _⟩
      · exact ⟨pre, q0, ev, q1, alone hpre host0 io step hbel habv hup hdown (htm.imp (·.1) (·.1)), inv'⟩
      · rcases ends with ⟨-, inv', -, -⟩ | ⟨-, ag, qa, ev2, q2, aged, ends⟩ | ⟨no, _⟩
        · -- the fragment waits: the last turn is the last event
          obtain ⟨ids, events⟩ := turns
          have all := silent_of_turns (H := H) ⟨ids, events⟩
          have runs := ids.runs
          cases runs with
          | nil start =>
            subst start
            exact ⟨pre, q0, ev, _, alone hpre host0 io step hbel habv hup hdown (htm.imp (·.1) (·.1)), inv'⟩
          | @snoc es' mid _ e before last =>
            have quiet := all e (List.mem_append_right _ List.mem_cons_self)
            have kind := events e (List.mem_append_right _ List.mem_cons_self)
            refine ⟨_, mid, e, qn, joined hpre host0 io step hbel habv hup hdown (htm.imp (·.1) (·.1)) before
              (fun x i => all x (List.mem_append_left _ i)) last quiet.below quiet.above quiet.up quiet.down
              (.inr quiet.time) (fun refused => ?_), inv'⟩
            rcases kind with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact refused.elim
        · obtain ⟨drops, room⟩ := aged.room
          exact ⟨_, qa, ev2, q2, joined hpre host0 io step hbel habv hup hdown (htm.imp (·.1) (·.1))
            (IpLayerExpire.runs_append turns.ids.runs (runs_lossy aged.runs))
            (fun e i => (List.mem_append.mp i).elim (silent_of_turns turns e) (silent_of_aged aged.toSilentRun6 e))
            ends.step ends.below ends.above ends.up ends.down ends.time (fits_after_drop ends.step room), ends.inv⟩
        · cases no
      · cases no

end IpLayerTop
