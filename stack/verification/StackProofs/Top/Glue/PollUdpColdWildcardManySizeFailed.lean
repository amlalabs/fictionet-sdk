import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDropUnfit

/-! # One `Udp.queue_failed_v6` pass with queued cold UDP wildcards

The pass takes the first head whose IPv6 lookup failed. A wildcard at the head
has no lookup yet, so that head is always an ordinary packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizeFailed

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSizeQf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What filled the emptied `send_error` slot of `u`, if anything did: the entries
`drops` left their queues, and the last of them owes its report in `u'`. When
only wildcards left, the ordinary run did not move. -/
def ColdWildcardManyRefilled (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u u' : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked) : Prop :=
  ∃ es q' tagged' tracked' refusal' drops,
    q'.live = q.live ∧
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ es) q' ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ es) h ∧
    ColdWildcardDrops mem u.size4_max u.size6_max u.rows tracked drops u'.rows tracked' ∧
    u' = { u with
      rows := u'.rows, send_error := u'.send_error, send_error_at := u'.send_error_at } ∧
    coldWildcardOwed u' refusal' = drops.map (fun d => (d.report, d.occ)) ∧
    ColdWildcardManySizeMode mem (cfgWithLive c₀ q'.live) u' q'.res (ups (projectUdpHistory h)) n
      tagged' tracked' refusal' ∧
    (u'.send_error = none → q'.res.ReportSlotSound) ∧
    ((∀ d ∈ drops, d.occ.isSome) → es = [] ∧ q' = q ∧ tagged' = tagged)

/-- With no failed lookup at a head, no queued packet waits to be reported. -/
theorem ColdWildcardManyBody.slotSound {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (noneFailed : ∀ i sock, i.val < n.val → (uRowsSizeQf mem).row s.rows i = ok (some sock) →
      sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) : q.ReportSlotSound := by
  intro _ packet hMem
  rw [← b.queueMap] at hMem
  obtain ⟨⟨i, p⟩, he, rfl⟩ := List.mem_map.mp hMem
  obtain ⟨inside, sock, hRow⟩ := b.tagPresent _ he
  have hIn : p ∈ pendingAtRow i tagged := List.mem_filterMap.mpr ⟨(i, p), he, by simp⟩
  have tails := b.tailsReady i p
  cases hFirst : coldWildcardAt tracked i 0 with
  | true => rw [tails (by rw [hFirst]; exact hIn)]; rfl
  | false =>
    rw [hFirst] at tails
    have hLen : sock.tx.len ≠ 0#usize := fun h => by
      obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside hRow).tx
      have hNil : es = [] := List.eq_nil_of_length_eq_zero (by rw [← queue.view.len, h]; rfl)
      subst hNil
      have := queue.ordinary
      rw [List.forall₂_nil_left_iff.mp this] at hIn
      cases hIn
    have head := b.heads i sock inside hRow hLen
    rw [ite_eq_right (by simp [hFirst])] at head
    obtain ⟨p₀, hHead, status⟩ := head
    cases hPend : pendingAtRow i tagged with
    | nil => rw [hPend] at hIn; cases hIn
    | cons p₁ ps =>
      rw [hPend] at hHead hIn tails
      obtain rfl := Option.some.inj hHead
      rcases List.mem_cons.mp hIn with rfl | hTail
      · have hWait := noneFailed i sock inside hRow hLen
        dsimp only
        generalize sock.wait_v6 = w at status hWait
        generalize p.resolution = r at status
        cases status with
        | failed _ => exact (hWait rfl).elim
        | _ => rfl
      · rw [tails (by simpa using hTail)]; rfl

theorem ColdWildcardManyBody.queue_failed_step {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    (rows : RowsOk (uRowsSizeQf mem))
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (free : s.send_error = none)
    (b : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n
      tagged tracked none)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    ColdWildcardManyRefilled mem c₀ facts₀ n s s' l h q tagged tracked := by
  have readback := queue_failed_resolution_readback mem s s' n b.count run
  have noErrors : q.res.udp.errors = [] := by
    have := b.report; rw [ColdWildcardManyReport, free] at this; exact this
  cases readback.1 with
  | unchanged =>
    exact ⟨[], q, tagged, tracked, none, [], rfl, by simpa using ran, by simpa using kept, .nil _ _, rfl,
      by simp [coldWildcardOwed, free], .normal (Or.inl free) b, fun h0 => b.slotSound (readback.2 h0),
      fun _ => ⟨rfl, rfl, rfl⟩⟩
  | @queued i sock popped inside hRow failed hLen refuse =>
    obtain ⟨m, es, met, pay, queue⟩ := b.head_queue inside hRow hLen
    obtain ⟨tx', taken⟩ := refuse_takes_head rows hRow queue.view refuse
    have first : coldWildcardAt tracked i 0 = false := by
      rw [← Bool.not_eq_true]
      intro hFirst
      have head := b.heads i sock inside hRow hLen
      rw [ite_eq_left hFirst, failed] at head
      cases head
    obtain ⟨earlier, packet, later, split, noEarlier, status, _, body⟩ :=
      b.pop_ordinary inside hRow queue first taken (some .AddressUnreachable6) i
        (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp) (Or.inr (ne_unfit inside))
        (Or.inr phases)
    rw [failed] at status
    obtain ⟨token, debt⟩ := status.failed_token
    let q' : RunWithConfig :=
      { res := coldWildcardRunWith q.res (earlier ++ later) (q.res.udp.host.sent + 1)
          [.addressUnreachable6], live := q.live }
    have pendingEq : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← b.queueMap, split, List.map_append, List.map_cons]
    have step : Udp.Host.ResolutionEvent.step (Message := Msg) (effectiveConfigFacts facts₀ c₀ q.live)
        q.res .refill q'.res := by
      refine ⟨b.agrees, rfl, ?_⟩
      change Udp.Host.QueueResolutionError q.res.udp q.res.pending q'.res.udp q'.res.pending
      rw [pendingEq]
      have sends : q.res.udp.sending =
          (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, pendingEq]
      simpa only [q', coldWildcardRunWith, List.map_append] using
        Udp.Host.QueueResolutionError.queue q.res.udp packet (earlier.map Prod.snd)
          (later.map Prod.snd) token debt noErrors sends
    let ev : RetainedUdpEvent := .configured (.pull (.base .refill))
    have ran' : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ [ev]) q' :=
      Rfc.Runs.snoc ran ⟨rfl, step⟩
    have kept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [ev]) h := by
      simpa only [List.append_nil] using
        kept_append_retained_events (step := []) kept ⟨_, ran'⟩ rfl rfl .nil .nil
    have hOcc : coldWildcardOccAt tracked i 0 = none :=
      Option.not_isSome_iff_eq_none.mp (by rw [← coldWildcardAt_eq_isSome, first]; simp)
    let d : ColdWildcardManyDrop := ⟨i, m, none, .IpResult (some i) (.Refused .AddressUnreachable6)⟩
    have gone : ColdWildcardDropAt mem s.size4_max s.size6_max s.rows tracked d popped.rows
        (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) :=
      ⟨⟨sock, tx', es, met, pay, hRow, taken.rowAt, .unresolved failed rfl rfl, queue.view, taken.view,
        fun _ h => by cases h⟩, taken.rowOther, taken.count, hOcc.symm, rfl⟩
    refine ⟨[ev], q', earlier ++ later, _, none, [d], rfl, ran', kept', .cons gone (.nil _ _), ?_, ?_,
      .normal (Or.inr (ne_unfit inside)) body, (fun h0 => by cases h0), fun all => ?_⟩
    · conv_lhs => rw [taken.frame]
    · simp [coldWildcardOwed, ne_unfit inside, d]
    · have := all d (List.mem_singleton.mpr rfl); cases this

end ColdWildcardManySizeFailed

#print axioms ColdWildcardManyBody.slotSound
#print axioms ColdWildcardManyBody.queue_failed_step

end StackGlue.Poll
