import DnsEngineSpec

/-! # A send always has a free port and a free ID

The counting argument the Tick proof needs to decide `resourceFailure`
exactly (RFC 5452 section 9.2, RFC 7766 section 6.2.1). This file reads
only the spec.

* `sendShape_udp_exists`: a due UDP lookup with a next server `e` and a
  configured source `l` of `e`'s family has a send of the spec's shape. Its
  source port is a port from 1024 up that is not excluded and is not the
  local port of any UDP transmission in flight, so its route is new and
  every ID is fresh. There are 64512 such candidates and at most
  `maxLookups * workLimit + excludedPorts.length` ports are ruled out.
* `sendShape_tcp_exists`: a due TCP lookup with a next server `e` and a
  client connection to it has a send of the spec's shape on that
  connection, with an ID no transmission in flight uses (65536 candidates).

The pigeonhole step is `exists_not_mem`: a duplicate-free candidate list
longer than the forbidden list has a member outside it. -/

namespace DnsEngineRust.Ports

open DnsEngine

/-- A duplicate-free list longer than `forbidden` has a member outside it. -/
theorem exists_not_mem {α : Type} [DecidableEq α] :
    ∀ (forbidden cand : List α), cand.Nodup → forbidden.length < cand.length →
      ∃ x ∈ cand, x ∉ forbidden
  | [], cand, _, hlen => by
    cases cand with
    | nil => simp at hlen
    | cons x _ => exact ⟨x, List.mem_cons_self, List.not_mem_nil⟩
  | f :: fs, cand, hnd, hlen => by
    have hlen' : fs.length < (cand.erase f).length := by
      have h2 : cand.length ≤ (cand.erase f).length + 1 := by
        rw [List.length_erase]; split <;> omega
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨x, hx, hxf⟩ := exists_not_mem fs (cand.erase f) (hnd.erase f) hlen'
    have hne : x ≠ f := fun h => by
      subst h
      exact (List.Nodup.not_mem_erase hnd) hx
    exact ⟨x, List.mem_of_mem_erase hx, by simp [hne, hxf]⟩

/-- A flat map whose pieces have at most `w` members has at most
`length * w`. -/
theorem flatMap_length_le {α β : Type} (f : α → List β) (w : Nat) :
    ∀ (ps : List α), (∀ q ∈ ps, (f q).length ≤ w) → (ps.flatMap f).length ≤ ps.length * w
  | [], _ => by simp
  | q :: qs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h q List.mem_cons_self
    have h2 := flatMap_length_le f w qs fun x hx => h x (List.mem_cons_of_mem q hx)
    rw [Nat.succ_mul]
    omega

/-- The local port of a UDP transmission. -/
def udpPort (a : Attempt) : Option (Fin (2^16)) :=
  match a.route with
  | .udp l _ => some l.port
  | .tcp _ => none

/-- The local ports of every UDP transmission in flight. -/
def udpPorts (ps : List Pending) : List (Fin (2^16)) :=
  ps.flatMap fun q => q.attempts.filterMap udpPort

/-- The IDs of every transmission in flight. -/
def ids (ps : List Pending) : List (Fin (2^16)) :=
  ps.flatMap fun q => q.attempts.map (·.id)

theorem udpPorts_length {cfg : Config} {ps : List Pending}
    (hatt : ∀ q ∈ ps, q.attempts.length ≤ cfg.workLimit) :
    (udpPorts ps).length ≤ ps.length * cfg.workLimit :=
  flatMap_length_le _ _ ps fun q hq => Nat.le_trans (List.length_filterMap_le _ _) (hatt q hq)

theorem ids_length {cfg : Config} {ps : List Pending}
    (hatt : ∀ q ∈ ps, q.attempts.length ≤ cfg.workLimit) :
    (ids ps).length ≤ ps.length * cfg.workLimit :=
  flatMap_length_le _ _ ps fun q hq => by rw [List.length_map]; exact hatt q hq

theorem mem_udpPorts {ps : List Pending} {q : Pending} (hq : q ∈ ps) {a : Attempt}
    (ha : a ∈ q.attempts) {l r : Dns.Endpoint} (hr : a.route = .udp l r) :
    l.port ∈ udpPorts ps :=
  List.mem_flatMap.mpr ⟨q, hq, List.mem_filterMap.mpr ⟨a, ha, by simp [udpPort, hr]⟩⟩

theorem mem_ids {ps : List Pending} {q : Pending} (hq : q ∈ ps) {a : Attempt}
    (ha : a ∈ q.attempts) : a.id ∈ ids ps :=
  List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

/-- The ports from 1024 up. -/
def highPorts : List (Fin (2^16)) :=
  (List.finRange 64512).map fun n => ⟨n.val + 1024, by omega⟩

theorem highPorts_nodup : highPorts.Nodup := by
  unfold highPorts
  refine List.Pairwise.map _ ?_ (List.nodup_finRange _)
  intro a b hab h
  apply hab
  have := congrArg Fin.val h
  simp only at this
  exact Fin.ext (by omega)

theorem highPorts_length : highPorts.length = 64512 := by
  unfold highPorts
  rw [List.length_map, List.length_finRange]

theorem mem_highPorts {x : Fin (2^16)} (h : x ∈ highPorts) : 1024 ≤ x.val := by
  unfold highPorts at h
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
  simp

/-- A port from 1024 up that is not excluded and is no UDP transmission's
local port. -/
theorem free_port {cfg : Config} {ps : List Pending} (hcount : ps.length ≤ cfg.maxLookups)
    (hatt : ∀ q ∈ ps, q.attempts.length ≤ cfg.workLimit)
    (hports : cfg.maxLookups * cfg.workLimit + cfg.excludedPorts.length < 64512) :
    ∃ x : Fin (2^16), 1024 ≤ x.val ∧ x ∉ cfg.excludedPorts ∧ x ∉ udpPorts ps := by
  have hlen := udpPorts_length hatt
  have hmul : ps.length * cfg.workLimit ≤ cfg.maxLookups * cfg.workLimit :=
    Nat.mul_le_mul_right _ hcount
  obtain ⟨x, hx, hnot⟩ := exists_not_mem (cfg.excludedPorts ++ udpPorts ps) highPorts
    highPorts_nodup (by rw [List.length_append, highPorts_length]; omega)
  simp only [List.mem_append, not_or] at hnot
  exact ⟨x, mem_highPorts hx, hnot.1, hnot.2⟩

/-- An ID no transmission in flight uses. -/
theorem free_id {cfg : Config} {ps : List Pending} (hcount : ps.length ≤ cfg.maxLookups)
    (hatt : ∀ q ∈ ps, q.attempts.length ≤ cfg.workLimit)
    (hports : cfg.maxLookups * cfg.workLimit + cfg.excludedPorts.length < 64512) :
    ∃ x : Fin (2^16), x ∉ ids ps := by
  have hlen := ids_length hatt
  have hmul : ps.length * cfg.workLimit ≤ cfg.maxLookups * cfg.workLimit :=
    Nat.mul_le_mul_right _ hcount
  obtain ⟨x, _, hnot⟩ := exists_not_mem (ids ps) (List.finRange (2^16)) (List.nodup_finRange _)
    (by rw [List.length_finRange]; omega)
  exact ⟨x, hnot⟩

/-- RFC 1035 section 7.2: the least timeout is allowed for every
prediction. -/
theorem timeoutOk_exists (minimum predicted : Nat) :
    ∃ t, TimersSpec.Dns.TimeoutOk minimum predicted t :=
  ⟨max minimum ((3 * predicted + 1) / 2), by unfold TimersSpec.Dns.TimeoutOk; constructor <;> omega⟩

/-- A delay `RetryDelay` allows exists for every history. -/
theorem retryDelay_exists (cfg : Config) (history : List (Dns.Endpoint × Dns.Endpoint × Nat))
    (l r : Dns.Endpoint) : ∃ delay, RetryDelay cfg history l r delay := by
  unfold RetryDelay
  exact timeoutOk_exists _ _

theorem sendShape_udp_exists {cfg : Config} {s : State} {p : Pending} {e l : Dns.Endpoint}
    (hp : p ∈ s.lookups) (hdead : s.now < p.request.deadline) (hdue : p.next ≤ s.now)
    (hwork : 0 < p.remaining) (hudp : p.tcp = false) (hnext : NextServer cfg p e)
    (hl : l ∈ cfg.sources) (hfam : SameFamily l e)
    (hcount : s.lookups.length ≤ cfg.maxLookups)
    (hatt : ∀ q ∈ s.lookups, q.attempts.length ≤ cfg.workLimit)
    (hports : cfg.maxLookups * cfg.workLimit + cfg.excludedPorts.length < 64512) :
    ∃ a d, SendShape cfg s p e a d := by
  obtain ⟨x, hx, hex, hfree⟩ := free_port hcount hatt hports
  let src : Dns.Endpoint := ⟨l.addr, x⟩
  obtain ⟨delay, hdelay⟩ := retryDelay_exists cfg s.rtts src e
  refine ⟨⟨.udp src e, 0, p.current, queryOpt p.udpSize p.edns, s.now⟩, delay, hp, hdead, hdue,
    hwork, hnext, rfl, rfl, rfl, ⟨?_, ?_⟩, hudp, rfl, ⟨l, hl, rfl⟩, hfam, ⟨Or.inr hx, hex⟩, hdelay⟩
  · intro other ho old hold hroute
    exact absurd (mem_udpPorts ho hold hroute.symm) hfree
  · intro other ho _ old hold l1 r1 l2 r2 h1 h2 heq
    cases h1
    have hx2 : x = l2.port := heq
    exact hfree (hx2 ▸ mem_udpPorts ho hold h2)

theorem sendShape_tcp_exists {cfg : Config} {s : State} {p : Pending} {e : Dns.Endpoint}
    {c : Connection} (hp : p ∈ s.lookups) (hdead : s.now < p.request.deadline)
    (hdue : p.next ≤ s.now) (hwork : 0 < p.remaining) (htcp : p.tcp = true)
    (hnext : NextServer cfg p e) (hc : c ∈ s.connections) (hcl : c.client = true)
    (hr : c.remote = e) (hcount : s.lookups.length ≤ cfg.maxLookups)
    (hatt : ∀ q ∈ s.lookups, q.attempts.length ≤ cfg.workLimit)
    (hports : cfg.maxLookups * cfg.workLimit + cfg.excludedPorts.length < 64512) :
    ∃ a d, SendShape cfg s p e a d := by
  obtain ⟨x, hfree⟩ := free_id hcount hatt hports
  refine ⟨⟨.tcp c.key, x, p.current, queryOpt p.udpSize p.edns, s.now⟩, cfg.tcpWait, hp, hdead,
    hdue, hwork, hnext, rfl, rfl, rfl, ⟨?_, ?_⟩, htcp, rfl, ⟨c, hc, rfl, hcl, hr⟩⟩
  · intro other ho old hold _ hid
    have hx : x = old.id := hid
    exact hfree (hx ▸ mem_ids ho hold)
  · intro other _ _ old _ l1 r1 l2 r2 h1
    cases h1

/-- For a due UDP lookup, a send of the spec's shape exists exactly when
some next server has a configured source of its family: the condition
`ServiceOne.resourceFailure` negates. -/
theorem udp_shape_iff {cfg : Config} {s : State} {p : Pending}
    (hp : p ∈ s.lookups) (hdead : s.now < p.request.deadline) (hdue : p.next ≤ s.now)
    (hwork : 0 < p.remaining) (hudp : p.tcp = false)
    (hcount : s.lookups.length ≤ cfg.maxLookups)
    (hatt : ∀ q ∈ s.lookups, q.attempts.length ≤ cfg.workLimit)
    (hports : cfg.maxLookups * cfg.workLimit + cfg.excludedPorts.length < 64512) :
    (∃ e a d, SendShape cfg s p e a d) ↔
      ∃ e l, NextServer cfg p e ∧ l ∈ cfg.sources ∧ SameFamily l e := by
  constructor
  · rintro ⟨e, a, d, _, _, _, _, hnext, _, _, _, _, hroute⟩
    revert hroute
    cases a.route with
    | tcp key =>
      intro hroute
      rw [hudp] at hroute
      cases hroute.1
    | udp l r =>
      intro hroute
      obtain ⟨_, rfl, ⟨src, hsrc, haddr⟩, hfam, _, _⟩ := hroute
      refine ⟨r, src, hnext, hsrc, ?_⟩
      unfold SameFamily at hfam ⊢
      rw [haddr]
      exact hfam
  · rintro ⟨e, l, hnext, hl, hfam⟩
    exact ⟨e, sendShape_udp_exists hp hdead hdue hwork hudp hnext hl hfam hcount hatt hports⟩

#print axioms udp_shape_iff
#print axioms sendShape_udp_exists
#print axioms sendShape_tcp_exists

end DnsEngineRust.Ports
