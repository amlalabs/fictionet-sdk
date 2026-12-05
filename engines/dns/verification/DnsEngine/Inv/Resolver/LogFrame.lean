import DnsEngine.Record.Resolver
import DnsEngine.Inv.Resolver.LogDef

/-! # Field-indexed frame for the resolver's lookup-life invariant

`Inv2Part` names the parts of the resolver state and event trace that `Inv2`
clauses read, `Inv2Fld` names all 20 fields of `Inv2`, `inv2_iff` checks both
directions against `Inv2`, and `inv2_frame` keeps every clause that reads no
changed part. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResolverInv DnsEngineCancel DnsResolverRecord

namespace DnsResolverLog

variable {L S A C Q P X : Usize}

/-- Parts of the resolver state and event trace that `Inv2` clauses read. -/
inductive Inv2Part where
  | dns (p : DnsPart)
  | live
  | nowLe
  | tr
  deriving DecidableEq

/-- What it means for an `Inv2Part` to be preserved from `(tr, s)` to
`(tr', s')`. `live` means the live lookup list is unchanged; `nowLe` means the
clock did not move backwards. -/
def Inv2Part.Same (p : Inv2Part) (tr tr' : List (LEv S)) (s s' : Dns L S A C Q P X) : Prop :=
  match p with
  | .dns q => q.Same s s'
  | .live => DnsEngineCancel.live s'.lookups = DnsEngineCancel.live s.lookups
  | .nowLe => s.now.val ≤ s'.now.val
  | .tr => tr' = tr

theorem Inv2Part.Same.refl (p : Inv2Part) (tr : List (LEv S)) (s : Dns L S A C Q P X) :
    p.Same tr tr s s := by
  cases p with
  | dns q => exact DnsPart.Same.refl q s
  | live => rfl
  | nowLe => exact Nat.le_refl _
  | tr => rfl

/-- Parts of `Dns` that no `Inv2` field reads. -/
def Inv2Part.unread : List Inv2Part :=
  [ .dns .opening_count, .dns .client_credits, .dns .draw, .dns .server_idle,
    .dns .rtts, .dns .opening ]

/-- One constructor per field of `Inv2`. -/
inductive Inv2Fld where
  | slots
  | handles
  | begun
  | servers
  | queries
  | clock
  | backoff
  | armed
  | counted
  | strays
  | sendsCap
  | capped
  | worked
  | workCap
  | rowsGood
  | countedGe
  | optOk
  | fails
  | keysOk
  | tcpGe
  deriving DecidableEq

/-- Each field's exact statement. -/
def Inv2Fld.holds (m : Nat) (tr : List (LEv S)) (s : Dns L S A C Q P X) : Inv2Fld → Prop
  | .slots => SlotsOk s.lookups
  | .handles => (live s.lookups).Pairwise (fun a b => a.request.handle ≠ b.request.handle)
  | .begun => ∀ p ∈ live s.lookups, lastBegin tr p.request.handle = some p.request ∧
      endedIn tr p.request.handle = false
  | .servers => ∀ p ∈ live s.lookups, ServersOk p.request
  | .queries => ∀ xs, QueueProofs.Holds s.output xs → ∀ h route id q opt,
      Queued.Query h route id q opt ∈ xs → ∃ p ∈ live s.lookups, p.request.handle = h ∧
        q = questionOf p ∧ ∀ loc rem, route = .Udp loc rem →
          ∃ j, ∃ hj : j < S.val, j < cntOf p.request ∧ epOf rem = serverOf p.request j hj
  | .clock => ∀ e ∈ tr, ∀ t, e.time? = some t → t ≤ s.now.val
  | .backoff => ∀ xs, QueueProofs.Holds s.output xs → ∀ h d,
      BOk m (recordOfServer tr xs s.now.val h d)
  | .armed => ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
      j < cntOf p.request → ∀ t0,
        lastSend (recordOfServer tr xs s.now.val p.request.handle (serverOf p.request j hj)) =
          some t0 →
        t0 + m ≤ (p.server_next.val[j]'(by rw [p.server_next.property]; exact hj)).val
  | .counted => ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
      j < cntOf p.request →
        sendCount (recordOfServer tr xs s.now.val p.request.handle (serverOf p.request j hj)) ≤
          (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val
  | .strays => ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ d,
      (∀ j (hj : j < S.val), j < cntOf p.request → serverOf p.request j hj ≠ d) →
        sendCount (recordOfServer tr xs s.now.val p.request.handle d) = 0
  | .sendsCap => ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val), j < cntOf p.request →
      (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val ≤ s.config.retry_limit.val
  | .capped => ∀ xs, QueueProofs.Holds s.output xs → ∀ h d,
      (∀ p ∈ live s.lookups, p.request.handle ≠ h) →
      sendCount (recordOfServer tr xs s.now.val h d) ≤ s.config.retry_limit.val
  | .worked => ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups,
      workOf tr xs p.request.handle + p.remaining.val ≤ s.config.work_limit.val
  | .workCap => ∀ xs, QueueProofs.Holds s.output xs → ∀ h,
      (∀ p ∈ live s.lookups, p.request.handle ≠ h) →
      workOf tr xs h ≤ s.config.work_limit.val
  | .rowsGood => ∀ p ∈ live s.lookups, RowGood s.config (lifeOf tr p.request.handle) p
  | .countedGe => ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
      j < cntOf p.request →
        (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val ≤
          sendCount (recordOfServer tr xs s.now.val p.request.handle (serverOf p.request j hj))
  | .optOk => ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups,
      p.request.edns = .Required →
      OptAll (lifeOf tr p.request.handle) p.request.handle ∧
        ∀ r id q opt, Queued.Query p.request.handle r id q opt ∈ xs → opt.isSome
  | .fails => ∀ xs, QueueProofs.Holds s.output xs → ∀ h why, Queued.Failed h why ∈ xs →
      FailReason s.config tr h why s.now.val
  | .keysOk => (connsOf s).Pairwise (fun a b => a.key ≠ b.key)
  | .tcpGe => ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups, ∀ j (hj : j < S.val),
      j < cntOf p.request →
        (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val ≤
          tcpSends (lifeOf tr p.request.handle) p.request.handle (serverOf p.request j hj) +
            xs.countP (qTcpTo s p.request.handle (serverOf p.request j hj))

/-- Extract any field from `Inv2`. -/
theorem Inv2.field {m : Nat} {tr : List (LEv S)} {s : Dns L S A C Q P X}
    (h : Inv2 m tr s) : ∀ f : Inv2Fld, f.holds m tr s
  | .slots => h.slots
  | .handles => h.handles
  | .begun => h.begun
  | .servers => h.servers
  | .queries => h.queries
  | .clock => h.clock
  | .backoff => h.backoff
  | .armed => h.armed
  | .counted => h.counted
  | .strays => h.strays
  | .sendsCap => h.sendsCap
  | .capped => h.capped
  | .worked => h.worked
  | .workCap => h.workCap
  | .rowsGood => h.rowsGood
  | .countedGe => h.countedGe
  | .optOk => h.optOk
  | .fails => h.fails
  | .keysOk => h.keysOk
  | .tcpGe => h.tcpGe

/-- Build `Inv2` from all of its fields. -/
theorem Inv2.ofFields {m : Nat} {tr : List (LEv S)} {s : Dns L S A C Q P X}
    (h : ∀ f : Inv2Fld, f.holds m tr s) : Inv2 m tr s :=
  { slots := h .slots
    handles := h .handles
    begun := h .begun
    servers := h .servers
    queries := h .queries
    clock := h .clock
    backoff := h .backoff
    armed := h .armed
    counted := h .counted
    strays := h .strays
    sendsCap := h .sendsCap
    capped := h .capped
    worked := h .worked
    workCap := h .workCap
    rowsGood := h .rowsGood
    countedGe := h .countedGe
    optOk := h .optOk
    fails := h .fails
    keysOk := h .keysOk
    tcpGe := h .tcpGe }

/-- `Inv2` is equivalent to holding every `Inv2Fld`. -/
theorem inv2_iff {m : Nat} {tr : List (LEv S)} {s : Dns L S A C Q P X} :
    Inv2 m tr s ↔ ∀ f : Inv2Fld, f.holds m tr s :=
  ⟨Inv2.field, Inv2.ofFields⟩

/-- Which parts of the state and event trace each `Inv2` field reads. -/
def Inv2Fld.reads : Inv2Fld → List Inv2Part
  | .slots => [.dns .lookups]
  | .handles => [.live]
  | .begun => [.live, .tr]
  | .servers => [.live]
  | .queries => [.dns .output, .live]
  | .clock => [.tr, .nowLe]
  | .backoff => [.tr, .dns .output, .dns .now]
  | .armed => [.tr, .dns .output, .dns .now, .live]
  | .counted => [.tr, .dns .output, .dns .now, .live]
  | .strays => [.tr, .dns .output, .dns .now, .live]
  | .sendsCap => [.live, .dns .config]
  | .capped => [.tr, .dns .output, .dns .now, .live, .dns .config]
  | .worked => [.tr, .dns .output, .live, .dns .config]
  | .workCap => [.tr, .dns .output, .live, .dns .config]
  | .rowsGood => [.live, .dns .config, .tr]
  | .countedGe => [.tr, .dns .output, .dns .now, .live]
  | .optOk => [.dns .output, .live, .tr]
  | .fails => [.dns .output, .dns .config, .tr, .nowLe]
  | .keysOk => [.dns .connections, .dns .connection_count]
  | .tcpGe => [.dns .output, .live, .tr, .dns .connections, .dns .connection_count]

/-- Whether field `f` reads at least one part in `changed`. -/
def Inv2Fld.Touched (f : Inv2Fld) (changed : List Inv2Part) : Bool :=
  f.reads.any (fun p => changed.contains p)

theorem Inv2Fld.not_mem_of_untouched {f : Inv2Fld} {changed : List Inv2Part}
    (hu : f.Touched changed = false) {p : Inv2Part} (hp : p ∈ f.reads) :
    p ∉ changed := by
  simp [Inv2Fld.Touched] at hu
  exact hu p hp

private theorem failReason_mono_now {cfg : Config P X} {tr : List (LEv S)} {h : U64}
    {why : Failure} {t1 t2 : Nat} (hr : FailReason cfg tr h why t1) (hle : t1 ≤ t2) :
    FailReason cfg tr h why t2 := by
  rcases hr with rfl | ⟨pre, hpre, hreq⟩
  · exact Or.inl rfl
  · obtain ⟨req, hbeg, hok⟩ := hreq
    refine Or.inr ⟨pre, hpre, .intro req ⟨hbeg, ?_⟩⟩
    cases why <;> simp only [FailOk] at hok ⊢ <;> first | exact hok | omega

/-- An untouched field carries across from `(tr, s)` to `(tr', s')`. -/
theorem Inv2Fld.frame {m : Nat} {tr tr' : List (LEv S)} {s s' : Dns L S A C Q P X}
    (f : Inv2Fld) (changed : List Inv2Part)
    (same : ∀ p, p ∉ changed → p.Same tr tr' s s')
    (hu : f.Touched changed = false)
    (hf : f.holds m tr s) : f.holds m tr' s' := by
  have hs : ∀ p ∈ f.reads, p.Same tr tr' s s' :=
    fun p hp => same p (Inv2Fld.not_mem_of_untouched hu hp)
  cases f with
  | slots =>
    have hl : s'.lookups = s.lookups := hs (.dns .lookups) (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, hl] using hf
  | handles =>
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, hlv] using hf
  | begun =>
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, hlv, htr] using hf
  | servers =>
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, hlv] using hf
  | queries =>
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, ho, hlv] using hf
  | clock =>
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have hle : s.now.val ≤ s'.now.val := hs .nowLe (by simp [Inv2Fld.reads])
    intro e he t ht
    rw [htr] at he
    exact Nat.le_trans (hf e he t ht) hle
  | backoff =>
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hn : s'.now = s.now := hs (.dns .now) (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, htr, ho, hn] using hf
  | armed =>
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hn : s'.now = s.now := hs (.dns .now) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, htr, ho, hn, hlv] using hf
  | counted =>
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hn : s'.now = s.now := hs (.dns .now) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, htr, ho, hn, hlv] using hf
  | strays =>
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hn : s'.now = s.now := hs (.dns .now) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, htr, ho, hn, hlv] using hf
  | sendsCap =>
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    have hc : s'.config = s.config := hs (.dns .config) (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, hlv, hc] using hf
  | capped =>
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hn : s'.now = s.now := hs (.dns .now) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    have hc : s'.config = s.config := hs (.dns .config) (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, htr, ho, hn, hlv, hc] using hf
  | worked =>
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    have hc : s'.config = s.config := hs (.dns .config) (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, htr, ho, hlv, hc] using hf
  | workCap =>
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    have hc : s'.config = s.config := hs (.dns .config) (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, htr, ho, hlv, hc] using hf
  | rowsGood =>
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    have hc : s'.config = s.config := hs (.dns .config) (by simp [Inv2Fld.reads])
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, hlv, hc, htr] using hf
  | countedGe =>
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hn : s'.now = s.now := hs (.dns .now) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, htr, ho, hn, hlv] using hf
  | optOk =>
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, ho, hlv, htr] using hf
  | fails =>
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hc : s'.config = s.config := hs (.dns .config) (by simp [Inv2Fld.reads])
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have hle : s.now.val ≤ s'.now.val := hs .nowLe (by simp [Inv2Fld.reads])
    intro xs hxs hh why hm
    rw [hc, htr]
    exact failReason_mono_now (hf xs (ho ▸ hxs) hh why hm) hle
  | keysOk =>
    have hcs : s'.connections = s.connections := hs (.dns .connections) (by simp [Inv2Fld.reads])
    have hcc : s'.connection_count = s.connection_count :=
      hs (.dns .connection_count) (by simp [Inv2Fld.reads])
    simpa [Inv2Fld.holds, connsOf, hcs, hcc] using hf
  | tcpGe =>
    have ho : s'.output = s.output := hs (.dns .output) (by simp [Inv2Fld.reads])
    have hlv : live s'.lookups = live s.lookups := hs .live (by simp [Inv2Fld.reads])
    have htr : tr' = tr := hs .tr (by simp [Inv2Fld.reads])
    have hcs : s'.connections = s.connections := hs (.dns .connections) (by simp [Inv2Fld.reads])
    have hcc : s'.connection_count = s.connection_count :=
      hs (.dns .connection_count) (by simp [Inv2Fld.reads])
    have hsrc : ∀ r, srcOf s' r = srcOf s r := fun r => by cases r <;> simp [srcOf, hcs, hcc]
    have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
      intro hh d; funext x; cases x with
      | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc]
      | _ => rfl
    intro xs hxs p hp j hj hjc
    rw [htr, hqt]
    rw [hlv] at hp
    exact hf xs (ho ▸ hxs) p hp j hj hjc

/-- Field-indexed frame for `Inv2`: prove only the fields whose `reads`
intersect `changed`. -/
theorem inv2_frame {m : Nat} {tr tr' : List (LEv S)} {s s' : Dns L S A C Q P X}
    (h : Inv2 m tr s) (changed : List Inv2Part)
    (same : ∀ p, p ∉ changed → p.Same tr tr' s s')
    (rest : ∀ f : Inv2Fld, f.Touched changed = true → f.holds m tr' s') :
    Inv2 m tr' s' :=
  Inv2.ofFields fun f =>
    match ht : f.Touched changed with
    | true => rest f ht
    | false => f.frame changed same ht (h.field f)

/-- Discharge `∀ p, p ∉ changed → p.Same tr tr' s s'` for `{ s with ... }` updates. -/
macro "inv2_same" : tactic =>
  `(tactic| (intro p hp; cases p with
    | dns q =>
      cases q <;>
        (first
        | exact absurd hp (by decide)
        | (clear hp; dsimp only [Inv2Part.Same, DnsPart.Same];
           first | done | rfl | assumption | simp only [*]))
    | live =>
      (first
      | exact absurd hp (by decide)
      | (clear hp; dsimp only [Inv2Part.Same];
         first | done | rfl | assumption | simp only [*]))
    | nowLe =>
      (first
      | exact absurd hp (by decide)
      | (clear hp; dsimp only [Inv2Part.Same];
         first | done | exact Nat.le_refl _ | assumption | simp only [*, Nat.le_refl]))
    | tr =>
      (first
      | exact absurd hp (by decide)
      | (clear hp; dsimp only [Inv2Part.Same];
         first | done | rfl | assumption | simp only [*]))))

end DnsResolverLog
