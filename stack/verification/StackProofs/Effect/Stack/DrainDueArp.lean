import IpLayer.Top.Wake
import StackProofs.Effect.Stack.DrainPull

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

/-! # `drain_link_up` with the ARP timer due

With nothing owed up and the discovery timer not due, a drain whose ARP
timer is due runs the link's ARP failure scan at the link's advanced clock,
hands IP one unreachable notice per neighbour the scan fails, in scan
order, and ends with nothing owed up. The ARP timer stays due: the scan
does not move it (`Link::fail_due_arp`). The loop's quiet facts with the ARP
timer due or not are `drain_link_up_loop_quiet` (`DrainPull`). -/

namespace StackDifftest

variable {R MB : Usize}

open fictionet_layer_link LinkLayerState

/-- No neighbour of `s` is a failed ARP resolution due at `now`. -/
def NoArpDue (s : ArrayLink) (now : U64) : Prop :=
  ∀ (j : Nat) row, s.neighbours.val[j]? = some row → ¬ ArpFailureDue row now

/-- IP took each notice `drain_link_up` handed it, the queued notices
`items` in order, and the upper layer was told after each.
Replaces `HandsUnreachable4` (unreachable IPv4 next hops only): a pull from
a ring at the ordinary limit with an untold router queues the router report
(`Link::pull_owed`), which the drain hands IP as well. -/
inductive HandsQueued {U : Type} (UpperInst : Upper U) (now : U64) :
    StackIp R MB → U → List OwedUp → StackIp R MB → U → Prop
  | none (ip : StackIp R MB) (u : U) : HandsQueued UpperInst now ip u [] ip u
  | one {ip delivered ip1 ip' : StackIp R MB} {u informed u1 u' : U}
      {item : OwedUp} {items : List OwedUp} {failure : Option U64}
      (taken : deliver_link_up_notice ip now (queuedNotice item) = ok (true, delivered))
      (read : StackEffect.takeResolutionFailure delivered = ok (failure, ip1))
      (handed : (match (generalizing := false) failure with
        | none => ok u
        | some token => UpperInst.failed_v6 u now token) = ok informed)
      (told : UpperInst.unblocked informed = ok u1)
      (rest : HandsQueued UpperInst now ip1 u1 items ip' u') :
      HandsQueued UpperInst now ip u (item :: items) ip' u'

theorem ringElems_length {α : Type} [Inhabited α] (buf : List α) (start len cap : Nat) :
    (ringElems buf start len cap).length = len := by
  simp [ringElems]

theorem arp_scan_length {now : U64} {i : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    final.owed_up_len.val = s.owed_up_len.val + failed.length := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih => rw [ih, step.length]; simp only [List.length_cons]; omega

/-- The scan from row `i` fails at most one address per row left. -/
theorem arp_scan_failed_le {now : U64} {i : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) : failed.length + i ≤ 8 := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => omega
  | expire _ _ ih => simp only [List.length_cons]; omega

/-- The scan appends one unreachable notice per failed row, in scan order. -/
theorem arp_scan_ring {now : U64} {i : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    ringElems final.owed_up.val final.owed_up_start.val final.owed_up_len.val 32 =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ failed.map OwedUp.Unreachable4 := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih => rw [ih, step.queue]; simp

/-- The scan from row `i` leaves the rows before `i` as they were. -/
theorem arp_scan_keeps_below {now : U64} {i : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    ∀ j, j < i → final.neighbours.val[j]? = s.neighbours.val[j]? := by
  induction scan with
  | done _ => intro j _; rfl
  | skip _ _ _ ih => intro j lt; exact ih j (by omega)
  | @expire i s updated final row failed step rest ih =>
    intro j lt
    rw [ih j (by omega), step.neighbours, List.getElem?_set_ne (by omega)]

/-- With room for every row's notice, the scan leaves no failed ARP
resolution due from row `i` on. -/
theorem arp_scan_cleared {now : U64} {i : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) :
    s.owed_up_len.val + (8 - i) < 32 →
      ∀ j, i ≤ j → ∀ row, final.neighbours.val[j]? = some row → ¬ ArpFailureDue row now := by
  induction scan with
  | done s =>
    intro _ j lo row read
    have rows : s.neighbours.val.length = 8 := s.neighbours.property
    rw [List.getElem?_eq_none (by omega)] at read
    cases read
  | @skip i s final row failed entry blocked rest ih =>
    intro room j lo target read
    have bound : i < 8 := by
      have h := (List.getElem?_eq_some_iff.mp entry).1
      rwa [s.neighbours.property] at h
    by_cases eq : j = i
    · subst eq
      rw [arp_scan_keeps_below rest j (by omega), entry] at read
      have same := Option.some.inj read
      subst same
      exact blocked.resolve_left (by omega)
    · exact ih (by omega) j (by omega) target read
  | @expire i s updated final row failed step rest ih =>
    intro room j lo target read
    have bound : i < 8 := by
      have h := (List.getElem?_eq_some_iff.mp step.entry).1
      rwa [s.neighbours.property] at h
    by_cases eq : j = i
    · subst eq
      have rows : j < s.neighbours.val.length := by rw [s.neighbours.property]; exact bound
      rw [arp_scan_keeps_below rest j (by omega), step.neighbours, List.getElem?_set_self rows] at read
      have same := Option.some.inj read
      subst same
      intro due
      have kept := due.1
      simp at kept
    · exact ih (by have := step.length; omega) j (by omega) target read

/-- A scan with no row due fails nothing and changes nothing. -/
theorem arp_scan_quiet {now : U64} {i : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now i s final failed) (quiet : NoArpDue s now) : final = s := by
  induction scan with
  | done _ => rfl
  | skip _ _ _ ih => exact ih quiet
  | expire step _ _ => exact absurd step.due (quiet _ _ step.entry)

theorem fail_due_arp_quiet (s : ArrayLink) (now : U64) (start : s.owed_up_start.val < 32)
    (length : s.owed_up_len.val ≤ 32) (quiet : NoArpDue s now) :
    Link.fail_due_arp Mem s now = ok s := by
  obtain ⟨final, failed, run, scan⟩ := fail_due_arp_read s now start length
  rw [run, arp_scan_quiet scan quiet]

/-- `pull_slow` on an upward queue whose first notice is `item`: the pull
hands it up, and the rest stay queued in order, followed by the router
report the pop retries (`retried scanned`). -/
theorem pull_slow_head (l : ArrayLink) (now : U64) (scanned : ArrayLink)
    (slow : ¬ (l.owed_up_len = 0#usize ∧ now < l.due ∧ now < l.arp_due))
    (ndQuiet : (clockAfter l now).val < l.due.val)
    (scan : (if clockAfter l now ≥ l.arp_due
        then Link.fail_due_arp Mem { l with now := clockAfter l now } (clockAfter l now)
        else ok { l with now := clockAfter l now }) = ok scanned)
    (item : OwedUp) (items : List OwedUp) (start : scanned.owed_up_start.val < 32)
    (ring : ringElems scanned.owed_up.val scanned.owed_up_start.val scanned.owed_up_len.val 32 = item :: items)
    (fits : scanned.owed_up_len.val = scanned.upward_notices.val → scanned.upward_notices.val ≤ 32)
    (place : scanned.nd.router_next.val < 2) :
    ∃ next,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Mem l now = ok (.Up (queuedNotice item), next) ∧
      next = { scanned with
        nd := { scanned.nd with router_told := next.nd.router_told }, owed_up := next.owed_up,
        owed_up_start := next.owed_up_start, owed_up_len := next.owed_up_len } ∧
      next.owed_up_start.val < 32 ∧
      next.owed_up_len.val = items.length + (retried scanned).length ∧
      untoldRouter next + (retried scanned).length = untoldRouter scanned ∧
      ringElems next.owed_up.val next.owed_up_start.val next.owed_up_len.val 32 = items ++ retried scanned := by
  have count := ringElems_length scanned.owed_up.val scanned.owed_up_start.val scanned.owed_up_len.val 32
  rw [ring, List.length_cons] at count
  obtain ⟨next, pull, frame, nextStart, nextLength, untold, order⟩ :=
    (pull_slow l now scanned slow ndQuiet scan).2 items.length count.symm start fits place
  rw [count, ring, List.cons_append] at order
  obtain ⟨first, rest⟩ := List.cons.inj order
  rw [← first] at pull
  exact ⟨next, pull, frame, by rw [nextStart]; exact Nat.mod_lt _ (by decide), nextLength, untold, rest.symm⟩

/-- `pull_slow` on an upward queue of unreachable IPv4 notices: the pull
hands up the first, and the rest stay queued in order, followed by the
router report the pop retries (`retried scanned`).
Restated from `next = { scanned with owed_up_start := next.owed_up_start, owed_up_len :=
next.owed_up_len } ∧ … ∧ ringElems … next … = hops.map OwedUp.Unreachable4`, with the new
premise that a full ring's limit fits the 32 places: the pop from a ring at the ordinary limit
with an untold router queues the router report and changes `router_told` (native test
`a_full_notice_queue_does_not_hide_router_expiry`). -/
theorem pull_slow_unreachable4 (l : ArrayLink) (now : U64) (scanned : ArrayLink)
    (slow : ¬ (l.owed_up_len = 0#usize ∧ now < l.due ∧ now < l.arp_due))
    (ndQuiet : (clockAfter l now).val < l.due.val)
    (scan : (if clockAfter l now ≥ l.arp_due
        then Link.fail_due_arp Mem { l with now := clockAfter l now } (clockAfter l now)
        else ok { l with now := clockAfter l now }) = ok scanned)
    (hop : U32) (hops : List U32) (start : scanned.owed_up_start.val < 32)
    (ring : ringElems scanned.owed_up.val scanned.owed_up_start.val scanned.owed_up_len.val 32 =
      (hop :: hops).map OwedUp.Unreachable4)
    (fits : scanned.owed_up_len.val = scanned.upward_notices.val → scanned.upward_notices.val ≤ 32)
    (place : scanned.nd.router_next.val < 2) :
    ∃ next,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Mem l now = ok (.Up (queuedNotice (.Unreachable4 hop)), next) ∧
      next = { scanned with
        nd := { scanned.nd with router_told := next.nd.router_told }, owed_up := next.owed_up,
        owed_up_start := next.owed_up_start, owed_up_len := next.owed_up_len } ∧
      next.owed_up_start.val < 32 ∧
      ringElems next.owed_up.val next.owed_up_start.val next.owed_up_len.val 32 =
        hops.map OwedUp.Unreachable4 ++ retried scanned := by
  obtain ⟨next, pull, frame, start, -, -, order⟩ :=
    pull_slow_head l now scanned slow ndQuiet scan (.Unreachable4 hop) (hops.map OwedUp.Unreachable4) start
      ring fits place
  exact ⟨next, pull, frame, start, order⟩

/-- From a link whose clock the pull does not move, whose discovery timer
is not due, whose ARP timer is due at `now`, and whose ARP scan has nothing
left to fail, the drain hands IP the notices the link owes up, in order,
then the router report it retries when the ring reaches the ordinary limit
with the router untold (`drainRetry`), and ends with nothing owed up and the
rest of the link as it was but the router told. -/
theorem drain_link_up_owed {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u') (now : U64) :
    ∀ (items : List OwedUp) (m : ArrayLink) (ip : StackIp R MB) (upper : U),
      ip.host.icmp.len = 0#usize → ip.host.six.len.val ≤ 8 →
      m.arp_due ≤ now → now.val < m.due.val → m.now.val < m.due.val → ¬ (callNow now > m.now) →
      NoArpDue m m.now → m.owed_up_start.val < 32 → m.owed_up_len.val ≤ 32 → m.nd.router_next.val < 2 →
      ringElems m.owed_up.val m.owed_up_start.val m.owed_up_len.val 32 = items →
      ∃ l' ip' upper', Stack.drain_link_up_loop UpperInst m ip upper now false = ok (l', ip', upper') ∧
        l' = { m with
          nd := { m.nd with router_told := l'.nd.router_told }, owed_up := l'.owed_up,
          owed_up_start := l'.owed_up_start, owed_up_len := l'.owed_up_len } ∧
        l'.owed_up_len = 0#usize ∧ l'.owed_up_start.val < 32 ∧
        HandsQueued UpperInst now ip upper (items ++ drainRetry m items.length) ip' upper' ∧
        ip'.reasm = ip.reasm ∧ ip'.host.icmp.len = 0#usize ∧ ip'.host.want_wake = ip.host.want_wake ∧
        ip'.host.ident4_wake = ip.host.ident4_wake := by
  suffices key : ∀ (k : Nat) (items : List OwedUp) (m : ArrayLink) (ip : StackIp R MB) (upper : U),
      m.owed_up_len.val + untoldRouter m = k →
      ip.host.icmp.len = 0#usize → ip.host.six.len.val ≤ 8 →
      m.arp_due ≤ now → now.val < m.due.val → m.now.val < m.due.val → ¬ (callNow now > m.now) →
      NoArpDue m m.now → m.owed_up_start.val < 32 → m.owed_up_len.val ≤ 32 → m.nd.router_next.val < 2 →
      ringElems m.owed_up.val m.owed_up_start.val m.owed_up_len.val 32 = items →
      ∃ l' ip' upper', Stack.drain_link_up_loop UpperInst m ip upper now false = ok (l', ip', upper') ∧
        l' = { m with
          nd := { m.nd with router_told := l'.nd.router_told }, owed_up := l'.owed_up,
          owed_up_start := l'.owed_up_start, owed_up_len := l'.owed_up_len } ∧
        l'.owed_up_len = 0#usize ∧ l'.owed_up_start.val < 32 ∧
        HandsQueued UpperInst now ip upper (items ++ drainRetry m items.length) ip' upper' ∧
        ip'.reasm = ip.reasm ∧ ip'.host.icmp.len = 0#usize ∧ ip'.host.want_wake = ip.host.want_wake ∧
        ip'.host.ident4_wake = ip.host.ident4_wake by
    intro items m ip upper
    exact key _ items m ip upper rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
  intro items m ip upper measure empty six arpDue hnow hlnow still quiet start bounded place ring
  have same : clockAfter m now = m.now := by unfold clockAfter; rw [ite_eq_right still]
  have count := ringElems_length m.owed_up.val m.owed_up_start.val m.owed_up_len.val 32
  rw [ring] at count
  have scan : (if clockAfter m now ≥ m.arp_due
      then Link.fail_due_arp Mem { m with now := clockAfter m now } (clockAfter m now)
      else ok { m with now := clockAfter m now }) = ok m := by
    rw [same]
    split
    · exact fail_due_arp_quiet m m.now start (by omega) quiet
    · rfl
  have slow : ¬ (m.owed_up_len = 0#usize ∧ now < m.due ∧ now < m.arp_due) := by
    intro h
    have : now.val < m.arp_due.val := h.2.2
    have : m.arp_due.val ≤ now.val := arpDue
    omega
  cases items with
  | nil =>
    rw [List.length_nil] at count
    have zero : m.owed_up_len = 0#usize := UScalar.eq_of_val_eq (by rw [← count]; rfl)
    have pull := (pull_slow m now m slow (by rw [same]; exact hlnow) scan).1 zero
    refine ⟨m, ip, upper, drain_link_up_loop_step_nothing UpperInst m m ip upper now pull, rfl, zero, start,
      ?_, rfl, empty, rfl, rfl⟩
    rw [List.length_nil, drainRetry_zero]
    exact .none ip upper
  | cons item items =>
    rw [List.length_cons] at count
    obtain ⟨next, pull, frame, nextStart, nextLength, untold, nextRing⟩ :=
      pull_slow_head m now m slow (by rw [same]; exact hlnow) scan item items start ring (fun _ => by omega) place
    obtain ⟨delivered, accept, reasm, midEmpty, wake, ident, deliveredSix⟩ :=
      deliver_notice_quiet ip now item empty six
    let mid := { delivered with failed_v6 := 0#u64 }
    let failure := if delivered.failed_v6 = 0#u64 then none else some delivered.failed_v6
    have read : StackEffect.takeResolutionFailure delivered = ok (failure, mid) :=
      read_notice_failure delivered
    have midSix : mid.host.six.len = ip.host.six.len := deliveredSix
    obtain ⟨informed, upper1, handed, told⟩ := dispatch_notice UpperInst hupper hfailed upper now failure
    have fields : next.now = m.now ∧ next.arp_due = m.arp_due ∧ next.due = m.due ∧
        next.neighbours = m.neighbours ∧ next.upward_notices = m.upward_notices ∧
        next.nd = { m.nd with router_told := next.nd.router_told } := by
      rw [frame]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := fields
    have nextQuiet : NoArpDue next next.now := by
      intro j row read; rw [n4] at read; rw [n1]; exact quiet j row read
    have retriedLe : (retried m).length ≤ 1 := by unfold retried; split <;> simp
    obtain ⟨l', ip', upper', tail, tailFrame, noUp, tailStart, hands, nextReasm, nextEmpty, nextWake, nextIdent⟩ :=
      ih (next.owed_up_len.val + untoldRouter next) (by omega) (items ++ retried m) next mid upper1 rfl midEmpty
        (by rw [midSix]; exact six) (by rw [n2]; exact arpDue) (by rw [n3]; exact hnow)
        (by rw [n1, n3]; exact hlnow) (by rw [n1]; exact still) nextQuiet nextStart (by omega) (by rw [n6]; exact place) nextRing
    have order : item :: (items ++ retried m ++ drainRetry next (items ++ retried m).length) =
        item :: items ++ drainRetry m (items.length + 1) := by
      rw [List.length_append, ← drainRetry_step (by omega) n5 n6 untold, List.append_assoc]
      rfl
    refine ⟨l', ip', upper', ?_, ring_frame_trans frame tailFrame, noUp, tailStart, ?_, nextReasm.trans reasm,
      nextEmpty, nextWake.trans wake, nextIdent.trans ident⟩
    · rw [StackEffect.drain_link_up_loop_step_up_notice UpperInst m next ip delivered mid
        upper informed upper1 now failure _ pull accept read handed told, tail]
    · rw [List.length_cons, ← order]
      exact .one accept read handed told hands

/-- `drain_link_up_owed` on a queue of unreachable IPv4 notices.
Restated from `l' = { m with owed_up_start := l'.owed_up_start, owed_up_len := l'.owed_up_len }`
and `HandsUnreachable4 UpperInst now ip upper hops ip' upper'`: a pop from a ring at the
ordinary limit with an untold router queues the router report, which the drain hands IP after
the unreachable notices, and changes `router_told` (native test
`a_full_notice_queue_does_not_hide_router_expiry`). -/
theorem drain_link_up_owed_unreachable4 {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u') (now : U64) :
    ∀ (hops : List U32) (m : ArrayLink) (ip : StackIp R MB) (upper : U),
      ip.host.icmp.len = 0#usize → ip.host.six.len.val ≤ 8 →
      m.arp_due ≤ now → now.val < m.due.val → m.now.val < m.due.val → ¬ (callNow now > m.now) →
      NoArpDue m m.now → m.owed_up_start.val < 32 → m.owed_up_len.val ≤ 32 → m.nd.router_next.val < 2 →
      ringElems m.owed_up.val m.owed_up_start.val m.owed_up_len.val 32 = hops.map OwedUp.Unreachable4 →
      ∃ l' ip' upper', Stack.drain_link_up_loop UpperInst m ip upper now false = ok (l', ip', upper') ∧
        l' = { m with
          nd := { m.nd with router_told := l'.nd.router_told }, owed_up := l'.owed_up,
          owed_up_start := l'.owed_up_start, owed_up_len := l'.owed_up_len } ∧
        l'.owed_up_len = 0#usize ∧ l'.owed_up_start.val < 32 ∧
        HandsQueued UpperInst now ip upper (hops.map OwedUp.Unreachable4 ++ drainRetry m hops.length) ip' upper' ∧
        ip'.reasm = ip.reasm ∧ ip'.host.icmp.len = 0#usize ∧ ip'.host.want_wake = ip.host.want_wake ∧
        ip'.host.ident4_wake = ip.host.ident4_wake := by
  intro hops m ip upper empty six arpDue hnow hlnow still quiet start bounded place ring
  have owed := drain_link_up_owed UpperInst hupper hfailed now (hops.map OwedUp.Unreachable4) m ip upper empty six arpDue
    hnow hlnow still quiet start bounded place ring
  rwa [List.length_map] at owed

/-- **The drain's loop with the ARP timer due.** With nothing owed up, the
discovery timer not due and the ARP timer due at `now`, the loop advances
the link's clock to `t = max l.now now`, runs the ARP failure scan at `t`
once, hands IP one unreachable IPv4 notice per neighbour the scan fails, in
scan order, then the router report it retries when the ring reaches the
ordinary limit with the router untold (`drainRetry`), the upper layer told
after each, and ends with nothing owed up. Only the clock, the neighbours
the scan failed, the upward queue and the router told change: the owed
frames, `due`, `arp_due` and the rest of the ND state are kept. IP's wake
inputs are kept as with the ARP timer not due.
Restated from `HandsUnreachable4 UpperInst now ip upper failed ip' upper'`, `l' = { scanned with
owed_up_start := l'.owed_up_start, owed_up_len := l'.owed_up_len }` and `l'.nd = l.nd`: with
`upward_notices` at most the number of failed neighbours, Ethernet and an untold router, a pop
from the full ring queues the router report, which IP then takes, and changes `router_told`
(native test `a_full_notice_queue_does_not_hide_router_expiry`). -/
theorem drain_link_up_loop_due_arp {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u')
    (l : ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
    (hzero : l.owed_up_len = 0#usize) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val) (harp : l.arp_due.val ≤ now.val)
    (empty : ip.host.icmp.len = 0#usize) (six : ip.host.six.len.val ≤ 8) (hnext : l.nd.router_next.val < 2) :
    ∃ scanned failed l' ip' upper',
      Link.fail_due_arp Mem { l with now := clockAfter l now } (clockAfter l now) = ok scanned ∧
      ArpFailureScan (clockAfter l now) 0 { l with now := clockAfter l now } scanned failed ∧
      Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
      HandsQueued UpperInst now ip upper (failed.map OwedUp.Unreachable4 ++ drainRetry l failed.length) ip' upper' ∧
      l' = { scanned with
        nd := { scanned.nd with router_told := l'.nd.router_told }, owed_up := l'.owed_up,
        owed_up_start := l'.owed_up_start, owed_up_len := l'.owed_up_len } ∧
      l'.owed_up_len = 0#usize ∧ l'.owed_up_start.val < 32 ∧
      l'.now = clockAfter l now ∧ (clockAfter l now).val = max l.now.val now.val ∧
      l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧ l'.owed_start = l.owed_start ∧
      l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = { l.nd with router_told := l'.nd.router_told } ∧
      ip'.reasm = ip.reasm ∧ ip'.host.icmp.len = 0#usize ∧ ip'.host.want_wake = ip.host.want_wake ∧
      ip'.host.ident4_wake = ip.host.ident4_wake := by
  have dueBound : l.due.val ≤ U64.max := by scalar_tac
  have clock : (clockAfter l now).val = max l.now.val now.val := by
    rw [clockAfter_val]; omega
  let a : ArrayLink := { l with now := clockAfter l now }
  obtain ⟨scanned, failed, run, trace⟩ :=
    fail_due_arp_read a (clockAfter l now) hstart (by change l.owed_up_len.val ≤ 32; rw [hzero]; decide)
  obtain ⟨frame, _, _⟩ := arp_scan_drain_frame trace
  have length := arp_scan_length trace
  have ring := arp_scan_ring trace
  change scanned.owed_up_len.val = l.owed_up_len.val + failed.length at length
  rw [hzero] at length ring
  have emptyRing : ringElems a.owed_up.val a.owed_up_start.val (0#usize : Usize).val 32 = [] := rfl
  rw [emptyRing, List.nil_append] at ring
  have cleared : NoArpDue scanned (clockAfter l now) := fun j row read =>
    arp_scan_cleared trace (by change l.owed_up_len.val + (8 - 0) < 32; rw [hzero]; decide) j (Nat.zero_le j) row read
  have slow : ¬ (l.owed_up_len = 0#usize ∧ now < l.due ∧ now < l.arp_due) := by
    intro h
    have : now.val < l.arp_due.val := h.2.2
    omega
  have arpDue : clockAfter l now ≥ l.arp_due := by
    change l.arp_due.val ≤ (clockAfter l now).val
    omega
  have scan : (if clockAfter l now ≥ l.arp_due
      then Link.fail_due_arp Mem { l with now := clockAfter l now } (clockAfter l now)
      else ok { l with now := clockAfter l now }) = ok scanned := by
    rw [ite_eq_left arpDue]; exact run
  have ndQuiet : (clockAfter l now).val < l.due.val := by omega
  have pulls := pull_slow l now scanned slow ndQuiet scan
  have scannedFields : ∀ x : ArrayLink, x = { scanned with
        nd := { scanned.nd with router_told := x.nd.router_told }, owed_up := x.owed_up,
        owed_up_start := x.owed_up_start, owed_up_len := x.owed_up_len } →
      x.now = clockAfter l now ∧ x.owed_len = l.owed_len ∧ x.owed = l.owed ∧ x.owed_start = l.owed_start ∧
      x.due = l.due ∧ x.arp_due = l.arp_due ∧ x.nd = { l.nd with router_told := x.nd.router_told } ∧
      x.neighbours = scanned.neighbours := by
    intro x hx
    rw [hx, frame]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have again : drainRetry scanned failed.length = drainRetry l failed.length :=
    drainRetry_congr failed.length (by rw [frame]) (by rw [frame]) (by rw [frame])
  cases failed with
  | nil =>
    have zero : scanned.owed_up_len = 0#usize := UScalar.eq_of_val_eq (by rw [length]; rfl)
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := scannedFields scanned rfl
    refine ⟨scanned, [], scanned, ip, upper, run, trace,
      drain_link_up_loop_step_nothing UpperInst l scanned ip upper now (pulls.1 zero), ?_, rfl, zero,
      by rw [frame]; exact hstart, n1, clock, n2, n3, n4, n5, n6, n7, rfl, empty, rfl, rfl⟩
    rw [List.length_nil, drainRetry_zero]
    exact .none ip upper
  | cons hop hops =>
    have scannedStart : scanned.owed_up_start.val < 32 := by rw [frame]; exact hstart
    have hopsBound := arp_scan_failed_le trace
    have z : (0#usize : Usize).val = 0 := rfl
    simp only [List.length_cons, z] at hopsBound length
    have fits : scanned.owed_up_len.val = scanned.upward_notices.val → scanned.upward_notices.val ≤ 32 := by
      intro full; omega
    obtain ⟨next, pull, keep, nextStart, nextLength, untold, nextRing⟩ :=
      pull_slow_head l now scanned slow ndQuiet scan (.Unreachable4 hop) (hops.map OwedUp.Unreachable4)
        scannedStart (by rw [ring]; rfl) fits (by rw [frame]; exact hnext)
    obtain ⟨delivered, accept, reasm, midEmpty, wake, ident, deliveredSix⟩ :=
      deliver_notice_quiet ip now (.Unreachable4 hop) empty six
    let mid := { delivered with failed_v6 := 0#u64 }
    let failure := if delivered.failed_v6 = 0#u64 then none else some delivered.failed_v6
    have read : StackEffect.takeResolutionFailure delivered = ok (failure, mid) :=
      read_notice_failure delivered
    have midSix : mid.host.six.len = ip.host.six.len := deliveredSix
    obtain ⟨informed, upper1, handed, told⟩ := dispatch_notice UpperInst hupper hfailed upper now failure
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := scannedFields next keep
    have nextFields : next.upward_notices = scanned.upward_notices ∧
        next.nd = { scanned.nd with router_told := next.nd.router_told } := by
      rw [keep]
      exact ⟨rfl, rfl⟩
    have retriedLe : (retried scanned).length ≤ 1 := by unfold retried; split <;> simp
    have nextQuiet : NoArpDue next next.now := by
      intro j row read; rw [n1]; rw [n8] at read; exact cleared j row read
    obtain ⟨l', ip', upper', tail, tailFrame, noUp, tailStart, hands, nextReasm, nextEmpty, nextWake, nextIdent⟩ :=
      drain_link_up_owed UpperInst hupper hfailed now (hops.map OwedUp.Unreachable4 ++ retried scanned) next mid upper1
        midEmpty (by rw [midSix]; exact six)
        (by rw [n6]; exact harp) (by rw [n5]; exact hnow) (by rw [n1, n5]; exact ndQuiet)
        (by rw [n1]; exact not_callNow_gt (by rw [clockAfter_val]; omega)) nextQuiet nextStart
        (by rw [nextLength, List.length_map]; omega) (by rw [n7]; exact hnext) nextRing
    have whole := ring_frame_trans keep tailFrame
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, -⟩ := scannedFields l' whole
    rw [List.length_cons] at again
    have order : OwedUp.Unreachable4 hop :: (hops.map OwedUp.Unreachable4 ++ retried scanned ++
          drainRetry next (hops.map OwedUp.Unreachable4 ++ retried scanned).length) =
        (hop :: hops).map OwedUp.Unreachable4 ++ drainRetry l (hops.length + 1) := by
      rw [← again, List.length_append, List.length_map,
        ← drainRetry_step (by omega) nextFields.1 nextFields.2 untold, List.append_assoc]
      rfl
    refine ⟨scanned, hop :: hops, l', ip', upper', run, trace, ?_, ?_,
      whole, noUp, tailStart, m1, clock, m2, m3, m4, m5, m6, m7,
      nextReasm.trans reasm, nextEmpty, nextWake.trans wake, nextIdent.trans ident⟩
    · rw [StackEffect.drain_link_up_loop_step_up_notice UpperInst l next ip delivered mid
        upper informed upper1 now failure _ pull accept read handed told, tail]
    · rw [List.length_cons, ← order]
      exact .one accept read handed told hands

/-- **`drain_link_up` with the ARP timer due.** The setting of
`drain_link_up_quiescent_rfc` with the ARP timer due at the stack's clock
(`arp_due ≤ last_now`) in place of not due: the drain returns, owes nothing
up, refreshes `link_due = min(link.due, link.arp_due)`, keeps the host's
RFC 4861 §6.3.2 link parameters and `arp_due` (the ARP scan does not move
it), and advances the link's clock to `max(link.now, last_now)`. The ARP
work left due is not slept on: unless the layer below deferred a frame at
the link's clock, the next poll is at once (`last_now`); after such a
deferral the link waits for its next time, so the next poll is the later
of `last_now` and the earliest of that time, IP's identification wake and
the ends of the static routes that IP's clock has not reached.
The premise `upward_notices ≤ 32` is new, as for `drain_link_up_quiescent_rfc`: a pull from a
ring at the ordinary limit with an untold router retries the router report, and past the
32-place ring that write fails, so without it the drain fails (Lean check: link owed_up_len =
upward_notices = 49, owed_up_start = 15, Ethernet, untold router). -/
theorem drain_link_up_due_arp {U : Type} (UpperInst : Upper U) (upper : U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u') (s : Stack R MB)
    (hstart : s.link.owed_up_start.val < 16)
    (hlnow : s.link.now.val < s.link.due.val)
    (hnow : s.last_now.val < s.link.due.val)
    (harp : s.link.arp_due.val ≤ s.last_now.val)
    (howed : s.link.owed_len = 0#usize)
    (hicmp : s.ip.host.icmp.len = 0#usize)
    (hreasm : s.ip.reasm.earliest = core.num.U64.MAX)
    (hwant : s.ip.host.want_wake = core.num.U64.MAX)
    (hsix : s.ip.host.six.len.val ≤ 8)
    (hnotices : s.link.upward_notices.val ≤ 32) (hnext : s.link.nd.router_next.val < 2) :
    ∃ s' upper', Stack.drain_link_up UpperInst s upper = ok (s', upper') ∧
      s'.link.owed_up_len = 0#usize ∧
      s'.link_due.val = min s'.link.due.val s'.link.arp_due.val ∧
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ ∧
      s'.link.arp_due = s.link.arp_due ∧
      s'.link.now.val = max s.link.now.val s.last_now.val ∧
      (LinkEffect.deferredAt s'.link.deferred s'.link.now = false →
        Stack.next_poll_ms s' s'.last_now core.num.U64.MAX = ok (some s'.last_now)) ∧
      (LinkEffect.deferredAt s'.link.deferred s'.link.now = true →
        ∃ w, Stack.next_poll_ms s' s'.last_now core.num.U64.MAX = ok (some w) ∧
          s'.last_now.val ≤ w.val ∧ ∀ t, s'.last_now.val ≤ t → (t < w.val ↔
            t < min (s'.link.now.val + 1) (U64.max - 1) ∧
            t < (if s.ip.host.ident4_wake.val = 0 then U64.max
              else min s.ip.host.ident4_wake.val (U64.max - 1)) ∧
            (∀ route ∈ s'.ip.host.routes4.val.take s'.ip.host.routes4_len.val,
              s'.ip.host.now.val < route.expires_at.val → t < route.expires_at.val) ∧
            ∀ route ∈ s'.ip.host.routes6.val.take s'.ip.host.routes6_len.val,
              s'.ip.host.now.val < route.expires_at.val → t < route.expires_at.val)) := by
  obtain ⟨l', ip', upper', hl', hup0, holen, _, _, hdue, harp_eq, hnd_eq, reasm, ipQuiet, want, ident,
      lnow, _, moved⟩ :=
    drain_link_up_loop_quiet UpperInst hupper hfailed (pendingLinkDrain s.link) s.link s.ip upper s.last_now
      hicmp rfl (by omega) hlnow hnow hsix hnotices hnext
  have dueBound : s.link.due.val ≤ U64.max := by scalar_tac
  have clk : l'.now = clockAfter s.link s.last_now := moved (fun h => by
    have : s.last_now.val < s.link.arp_due.val := h.2
    omega)
  have clkVal : l'.now.val = max s.link.now.val s.last_now.val := by
    rw [clk, clockAfter_val]; omega
  let ld := if l'.due < l'.arp_due then l'.due else l'.arp_due
  let s' : Stack R MB := { s with link := l', ip := ip', link_due := ld }
  have hsync : Stack.sync_link_due { s with link := l', ip := ip' } = ok s' := by
    rw [StackEffect.sync_link_due_eq]
    by_cases hlt : l'.due < l'.arp_due <;> simp [s', ld, hlt]
  have hld_val : s'.link_due.val = min s'.link.due.val s'.link.arp_due.val := by
    dsimp [s', ld]
    by_cases hlt : l'.due < l'.arp_due
    · have : l'.due.val < l'.arp_due.val := hlt
      simp [hlt]; omega
    · have : ¬ (l'.due.val < l'.arp_due.val) := hlt
      simp [hlt]; omega
  have hdrain : Stack.drain_link_up UpperInst s upper = ok (s', upper') := by
    unfold Stack.drain_link_up
    rw [hl']
    simp only [Std.bind_ok, Std.uncurry_apply_pair, hsync]
  -- The link's wake: its ARP timer, due now, or after a deferral at its
  -- time the next time.
  have hlo0 : s'.link.owed_len = 0#usize := by dsimp [s']; rw [holen]; exact howed
  have hup0' : s'.link.owed_up_len = 0#usize := hup0
  have arpVal : s'.link.arp_due.val = s.link.arp_due.val := by
    show l'.arp_due.val = _
    rw [harp_eq]
  have dueVal : s'.link.due.val = s.link.due.val := by
    show l'.due.val = _
    rw [hdue]
  have nowVal : s'.link.now.val = max s.link.now.val s.last_now.val := clkVal
  obtain ⟨lw, hlw, hlwv⟩ : ∃ lw : U64,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s'.link = ok lw ∧
      lw.val = (if LinkEffect.deferredAt s'.link.deferred s'.link.now = true
        then min (s'.link.now.val + 1) (U64.max - 1) else s'.link.arp_due.val) := by
    obtain ⟨wd, hwd, hrun⟩ := LinkEffect.wake_deferred_effect fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s'.link
    have hnoup : ¬ s'.link.owed_up_len > 0#usize := by rw [hup0']; decide
    have hlt : s'.link.arp_due < s'.link.due := by
      show s'.link.arp_due.val < s'.link.due.val
      omega
    have hle : s'.link.arp_due ≤ s'.link.now := by
      show s'.link.arp_due.val ≤ s'.link.now.val
      omega
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
    simp only [hup0', hlo0, show ¬ (0#usize > 0#usize) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, LinkEffect.deferred_now_eq,
      Std.bind_ok]
    simp only [hlt, ↓reduceIte, Std.bind_ok]
    by_cases hd : LinkEffect.deferredAt s'.link.deferred s'.link.now = true
    · simp only [hle, hd, ↓reduceIte, hwd]
      refine ⟨wd, rfl, ?_⟩
      cases hrun with
      | up h => exact absurd h hnoup
      | next _ _ hwv => exact hwv
      | timer _ hno => exact absurd (Or.inr (Or.inl hle)) hno
    · simp only [hle, hd, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
  -- With no ICMP message owed, a time is before IP's wake when it is before the identification and the routes' ends.
  obtain ⟨iw, iwRun, ends⟩ := IpLayerTop.before_wake_iff (StackEffect.stackMem R MB) (s := s'.ip) rfl rfl ipQuiet
    (want.trans hwant) ((congrArg (·.earliest) reasm).trans hreasm)
  simp only [show s'.ip.host.ident4_wake = s.ip.host.ident4_wake from ident, Slice.from_val] at ends
  let lower : U64 := if lw < iw then lw else iw
  have lowerVal : lower.val = min lw.val iw.val := by
    dsimp only [lower]
    split <;> scalar_tac
  have hlower : Stack.lower_wake s' = ok lower := by
    rw [StackEffect.lower_wake_eq, hlw, Std.bind_ok, iwRun, Std.bind_ok]
    dsimp only [lower]
    by_cases hlt : lw < iw <;> simp [hlt]
  have lowBound : lower.val < U64.max := by
    have : lw.val < U64.max := by
      rw [hlwv]
      split <;> omega
    omega
  have hmaxVal := LinkLayerState.u64_max_val
  have notMax : lower ≠ core.num.U64.MAX := by
    intro h
    have : lower.val = core.num.U64.MAX.val := by rw [h]
    omega
  have lowerMinMax : (if lower < core.num.U64.MAX then ok lower else ok core.num.U64.MAX) =
      (ok lower : Result U64) := by
    have hlt : lower < core.num.U64.MAX := by
      show lower.val < core.num.U64.MAX.val
      omega
    simp [hlt]
  have poll : Stack.next_poll_ms s' s'.last_now core.num.U64.MAX =
      ok (some (if lower < s'.last_now then s'.last_now else lower)) := by
    rw [StackEffect.next_poll_ms_eq, StackEffect.clamped_now_eq, StackEffect.clampedNow, ite_self]
    simp only [Std.bind_ok, hlower]
    rw [lowerMinMax]
    simp only [Std.bind_ok, notMax, ↓reduceIte]
    by_cases elapsed : lower < s'.last_now <;> simp [elapsed]
  have hparams :
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ := by
    dsimp [s']
    rw [hnd_eq]
  have lastVal : s'.last_now.val = s.last_now.val := rfl
  refine ⟨s', upper', hdrain, hup0, hld_val, hparams, harp_eq, nowVal, ?_, ?_⟩
  · intro hd
    rw [poll]
    rw [hd] at hlwv
    simp only [Bool.false_eq_true, ↓reduceIte] at hlwv
    by_cases elapsed : lower < s'.last_now
    · simp [elapsed]
    · have early : ¬ lower.val < s'.last_now.val := elapsed
      have same : lower = s'.last_now := UScalar.eq_of_val_eq (by omega)
      simp [same]
  · intro hd
    rw [hd] at hlwv
    simp only [↓reduceIte] at hlwv
    refine ⟨_, poll, by split <;> scalar_tac, fun t after => ?_⟩
    rw [← ends t, ← hlwv, ← Nat.lt_min, ← lowerVal]
    split
    · next elapsed =>
      have elapsed : lower.val < s'.last_now.val := elapsed
      omega
    · rfl

end StackDifftest
