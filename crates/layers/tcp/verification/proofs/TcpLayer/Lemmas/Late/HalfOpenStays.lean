import RfcFormTcpDataPutOff
import RfcFormTcpHeldRebuilt
import TcpLayer.Lemmas.HandshakeStays.HardIcmp
import TcpLayer.Lemmas.Late.CookieSeats
import TcpLayer.Lemmas.Late.LogBefore
import TcpLayer.Lemmas.Late.PutOffInLog
import TcpLayer.Lemmas.PeerFirstSyn
import TcpLayer.Lemmas.ReceiveGives.LastLog

/-! # The connection that has taken a SYN is the record's last one

`xs` reads a record's events `tl₁` and `ys` reads `tl₁ ++ tl₂`. Where the last connection of `ys` took its SYN before `tl₂`, it is
the last one of `xs` (`open_before`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives (Stays cut next_start later_not_fresh begun_not_fresh)

set_option autoImplicit false

namespace TcpLayerLate

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {tl tl₁ tl₂ : List (Tagged Message)} {xs ys zs : List (Inc Message)}
  {s s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h h₁ h₂ : Inc Message → Bool}

/-- `zs` reads the events `tl` of a record that the code wrote. -/
structure CodeRead (cfgOf : Secret → LocalConfig) (secret : Secret) (tolPpm : Nat) (tl : List (Tagged Message))
    (zs : List (Inc Message)) (s : Inc Message → Nat → List (Option Bool)) (h : Inc Message → Bool) : Prop where
  reads : RecReads cfgOf secret tolPpm tcpEndpointConfig tl zs s h
  stays : Stays tl
  cleanReopen : AllReopenClean zs
  cleanListen : AllListenStartClean zs
  openFirst : OpenFirst tl
  passiveFirst : PassiveFirst tl
  noPassiveIcmp : ActiveNoPassiveIcmp tl
  timer : TimerOpen tl
  text : TextPutOff tl
  /-- A hard ICMP error ends a passive OPEN only for a segment in flight, and right after it came. -/
  quoted : ∀ (k : Nat) z, zs[k]? = some z → ∀ u t w, z.own = u ++ .entry (.wire (.closed t (.hardIcmp true))) :: w →
    ∃ front e, ((zs.take k).map fun z => z.own).flatten ++ u = front ++ [.entry (.icmp t e)] ∧ TcpLayerHandshakeStays.Fatal e ∧
      e.seqInFlight z.agreed (proj (entries (z.carried ++ u))) = true
  cookies : OpensAtOnce tl
  listened : ∀ z ∈ zs, ∀ u w r m, z.own = u ++ .rebuilt (.received r m) :: w →
    (peerSyn (proj (entries u))).isSome = false ∧ activeOpen (z.carried ++ u) = false

/-- What the layer below put off is an event of the log itself. -/
theorem put_off_own (r : CodeRead cfgOf secret tolPpm tl zs s h) {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z)
    {t : Nat} {seq : UInt32} {syn : Bool} (put : .lowerDeferred t seq syn ∈ entries z.log) :
    .entry (.lowerDeferred t seq syn) ∈ z.own := by
  rcases TcpLayerReceiveGives.mem_entries.mp put with ⟨v, inside, of_⟩
  have is : v = .entry (.lowerDeferred t seq syn) := by
    cases v with
    | entry e => simp [entries] at of_; rw [of_]
    | rebuilt e =>
      simp [entries] at of_
      obtain ⟨_, _, bad⟩ | ⟨_, _, bad⟩ := rebuilt_segment_of_reads r.reads atZ (of_ ▸ inside) <;> cases bad
    | _ => simp [entries] at of_
  rw [is] at inside
  exact (List.mem_append.mp inside).resolve_left fun carried => by
    cases carried_no_timer r.reads r.cleanListen r.openFirst r.passiveFirst r.noPassiveIcmp r.timer _ _ atZ _ carried

/-- The last connection of `ys` took a SYN before the events `tl₂`. Then it was the last one of `xs`, and what the layer below
put off of it then is on its log. -/
theorem open_before (one : CodeRead cfgOf secret tolPpm tl₁ xs s₁ h₁)
    (two : CodeRead cfgOf secret tolPpm (tl₁ ++ tl₂) ys s₂ h₂) {c : Inc Message} (last : ys.getLast? = some c)
    (live : ended c.proto = false) {v : Ev Message} {rx : Rx} (syn : v ∈ c.own) (shows : rx ∈ rxs (proj (entries [v])))
    (is : rx.seg.isSyn = true ∧ rx.d.action = .process) (before : v ∉ tl₂.map Tagged.ev) :
    ∃ c₀, xs.getLast? = some c₀ ∧ ended c₀.proto = false ∧ (peerSyn c₀.proto).isSome = true ∧ c₀.proto <+: c.proto ∧
      ∀ since seq syn, .lowerDeferred since seq syn ∈ entries c₀.log → .lowerDeferred since seq syn ∈ entries c.log := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  have events := two.reads.2.2.2.2.2.1
  rw [List.map_append, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton] at events
  obtain ⟨a, taken, own⟩ : ∃ a, tl₁.map Tagged.ev = (front.map fun z => z.own).flatten ++ a ∧ c.own = a ++ tl₂.map Tagged.ev := by
    rcases List.append_eq_append_iff.mp events with ⟨a, -, late⟩ | ⟨a, taken, own⟩
    · exact (before (late ▸ List.mem_append_right _ syn)).elim
    · exact ⟨a, taken, own⟩
  have inside := (List.mem_append.mp (own ▸ syn)).resolve_right before
  have now_ : current (front ++ [c]) tl₁.length = some (c, c.carried ++ a) := by
    rw [show tl₁.length = (tl₁.map Tagged.ev).length from (List.length_map _).symm, taken, List.length_append, current_in_last,
      own, List.take_left' rfl]
  have known : (peerSyn (proj (entries (c.carried ++ a)))).isSome = true := by
    obtain ⟨u, w, rfl⟩ := List.append_of_mem inside
    unfold peerSyn
    refine List.find?_isSome.mpr ⟨rx, ?_, by simp [is.1, is.2]⟩
    rw [List.append_cons, ← List.append_assoc, ← List.append_assoc, entries_append, entries_append, proj_append, proj_append]
    simp only [rxs, List.filterMap_append, List.mem_append] at shows ⊢
    exact .inl (.inr shows)
  obtain ⟨c₀, last₀, proto, ⟨rest, whole⟩, size⟩ := events_before one.reads two.reads two.stays one.cleanReopen one.cleanListen
    two.cleanListen last live now_ fun none_ => by simp [none_, peerSyn, rxs] at known
  have more : c.proto = c₀.proto ++ proj (entries rest) := by rw [proto, ← proj_append, ← entries_append, whole]; rfl
  obtain ⟨front₁, front₂, tail, log₀, log, ⟨none_, -⟩, -, -⟩ := log_before one.reads two.reads one.stays two.stays one.cleanReopen
    one.cleanListen two.cleanListen one.openFirst two.openFirst one.passiveFirst two.passiveFirst one.noPassiveIcmp
    two.noPassiveIcmp one.timer two.timer last₀ last size live now_
  refine ⟨c₀, last₀, TcpLayerTopTimersTickReads.ended_of_ended_append_false (more ▸ live), proto ▸ known, ⟨_, more.symm⟩,
    fun since seq syn put => ?_⟩
  rw [log₀, entries_append] at put
  rw [← whole, log, entries_append, entries_append]
  exact List.mem_append_left _ (List.mem_append_right _ ((List.mem_append.mp put).resolve_left fun here => nomatch none_.no_timer _ here))

end TcpLayerLate
