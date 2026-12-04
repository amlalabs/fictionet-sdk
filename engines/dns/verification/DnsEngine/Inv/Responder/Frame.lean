import DnsEngine.Record.Responder
import DnsEngine.Lemmas.Responder.Lookup.Built.InvDef

/-! # Field-indexed frame for the responder lookup invariant

`RespInvPart` names the parts of the responder server, reply and section phase
that `DnsResponderLookupBuilt.Inv` reads, `RespInvFld` names its three fields,
`inv_iff` checks both directions against `Inv`, and `Inv.frame` keeps every
field that reads no changed part. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderRecord

namespace DnsResponderLookupBuilt

variable {M Z R B O S X : Type}

/-- Parts of the responder server, reply and section phase that `Inv` reads. -/
inductive RespInvPart where
  | server (p : ServerPart)
  | reply (p : ReplyPart)
  | phase
  deriving DecidableEq

/-- What it means for a `RespInvPart` to be preserved from `(ph, s, rp)` to
`(ph', s', rp')`. For `phase`, preservation means `rank ph ≤ rank ph'`. -/
def RespInvPart.Same (p : RespInvPart) (ph ph' : responder.resolve.Part)
    (s s' : responder.Server M Z R B O S X) (rp rp' : responder.write.Reply) : Prop :=
  match p with
  | .server q => q.Same s s'
  | .reply q => q.Same rp rp'
  | .phase => rank ph ≤ rank ph'

theorem RespInvPart.Same.refl (p : RespInvPart) (ph : responder.resolve.Part)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) :
    p.Same ph ph s s rp rp := by
  cases p with
  | server q => exact ServerPart.Same.refl q s
  | reply q => exact ReplyPart.Same.refl q rp
  | phase => exact le_rfl

/-- All 13 parts of `responder.write.Reply`, for steps that return an arbitrary
updated reply while keeping the store arenas untouched. -/
def RespInvPart.allReply : List RespInvPart :=
  [ .reply .rcode, .reply .aa, .reply .echo, .reply .qname_len, .reply .qtype, .reply .qclass,
    .reply .answers, .reply .authorities, .reply .opt, .reply .glue, .reply .extra,
    .reply .blocked, .reply .staged ]

/-- `Keeps` preserves every `ServerPart` other than `stage` and `sections`. -/
theorem serverPart_same_of_keeps {MI : responder.Memory M Z R B O S X} {k : Nat}
    {s s' : responder.Server M Z R B O S X} (hk : Keeps MI k s s') :
    ∀ p : ServerPart, p ∉ [.stage, .sections] → p.Same s s' := by
  obtain ⟨t, t2, rfl, -⟩ := hk
  intro p hp
  cases p <;> simp_all [ServerPart.Same]

/-- One constructor per field of `DnsResponderLookupBuilt.Inv`. -/
inductive RespInvFld where
  | good
  | data
  | rows
  deriving DecidableEq

/-- Each field's exact statement. -/
def RespInvFld.holds (MI : responder.Memory M Z R B O S X) (config : responder.Config)
    (held : List Dns.RR) (ph : responder.resolve.Part)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) : RespInvFld → Prop
  | .good => DnsResponderStore.StoreGood MI config s
  | .data => (dataOf MI s).held = held
  | .rows => ∃ L, Built MI s rp L ∧ AllFrom held L ∧ L.Open ph

/-- Extract any field from `Inv`. -/
theorem Inv.field {MI : responder.Memory M Z R B O S X} {config : responder.Config}
    {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) : ∀ f : RespInvFld, f.holds MI config held ph s rp
  | .good => h.good
  | .data => h.data
  | .rows => h.rows

/-- Build `Inv` from all of its fields. -/
theorem Inv.ofFields {MI : responder.Memory M Z R B O S X} {config : responder.Config}
    {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : ∀ f : RespInvFld, f.holds MI config held ph s rp) : Inv MI config held ph s rp :=
  { good := h .good
    data := h .data
    rows := h .rows }

/-- `Inv` is equivalent to holding every `RespInvFld`. -/
theorem inv_iff {MI : responder.Memory M Z R B O S X} {config : responder.Config}
    {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} :
    Inv MI config held ph s rp ↔ ∀ f : RespInvFld, f.holds MI config held ph s rp :=
  ⟨Inv.field, Inv.ofFields⟩

/-- Which parts of the server, reply and phase each `Inv` field reads. -/
def RespInvFld.reads : RespInvFld → List RespInvPart
  | .good =>
    [ .server .zones_len, .server .records_len, .server .blocked_len, .server .octets_len,
      .server .config, .server .zones, .server .records, .server .blocked, .server .octets,
      .server .stage, .server .sections ]
  | .data =>
    [ .server .records_len, .server .records, .server .octets ]
  | .rows =>
    [ .server .stage, .server .sections,
      .reply .staged, .reply .answers, .reply .authorities, .reply .opt,
      .reply .glue, .reply .extra, .phase ]

/-- Whether field `f` reads at least one part in `changed`. -/
def RespInvFld.Touched (f : RespInvFld) (changed : List RespInvPart) : Bool :=
  f.reads.any (fun p => changed.contains p)

theorem RespInvFld.not_mem_of_untouched {f : RespInvFld} {changed : List RespInvPart}
    (hu : f.Touched changed = false) {p : RespInvPart} (hp : p ∈ f.reads) :
    p ∉ changed := by
  simp [RespInvFld.Touched] at hu
  exact hu p hp

/-- An untouched field carries across from `(ph, s, rp)` to `(ph', s', rp')`. -/
theorem RespInvFld.frame {MI : responder.Memory M Z R B O S X} {config : responder.Config}
    {held : List Dns.RR} {ph ph' : responder.resolve.Part}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    (f : RespInvFld) (changed : List RespInvPart)
    (same : ∀ p, p ∉ changed → p.Same ph ph' s s' rp rp')
    (hu : f.Touched changed = false)
    (hf : f.holds MI config held ph s rp) : f.holds MI config held ph' s' rp' := by
  have hs : ∀ p ∈ f.reads, p.Same ph ph' s s' rp rp' :=
    fun p hp => same p (RespInvFld.not_mem_of_untouched hu hp)
  cases f with
  | good =>
    have hzl : s'.zones_len = s.zones_len := hs (.server .zones_len) (by simp [RespInvFld.reads])
    have hrl : s'.records_len = s.records_len := hs (.server .records_len) (by simp [RespInvFld.reads])
    have hbl : s'.blocked_len = s.blocked_len := hs (.server .blocked_len) (by simp [RespInvFld.reads])
    have hol : s'.octets_len = s.octets_len := hs (.server .octets_len) (by simp [RespInvFld.reads])
    have hcf : s'.config = s.config := hs (.server .config) (by simp [RespInvFld.reads])
    have hzn : s'.arenas.zones = s.arenas.zones := hs (.server .zones) (by simp [RespInvFld.reads])
    have hrc : s'.arenas.records = s.arenas.records := hs (.server .records) (by simp [RespInvFld.reads])
    have hbk : s'.arenas.blocked = s.arenas.blocked := hs (.server .blocked) (by simp [RespInvFld.reads])
    have hoc : s'.arenas.octets = s.arenas.octets := hs (.server .octets) (by simp [RespInvFld.reads])
    have hst : s'.arenas.stage = s.arenas.stage := hs (.server .stage) (by simp [RespInvFld.reads])
    have hsc : s'.arenas.sections = s.arenas.sections := hs (.server .sections) (by simp [RespInvFld.reads])
    have hArenas : s'.arenas = { s.arenas with stage := s.arenas.stage, sections := s.arenas.sections } := by
      cases ha1 : s.arenas
      cases ha2 : s'.arenas
      simp only [ha1, ha2] at hzn hrc hbk hoc hst hsc
      simp only [hzn, hrc, hbk, hoc, hst, hsc]
    have hEq : s' = { s with
        arenas := { s.arenas with stage := s.arenas.stage, sections := s.arenas.sections },
        scratch := s'.scratch } := by
      cases hs1 : s
      cases hs2 : s'
      simp only [hs1, hs2] at hzl hrl hbl hol hcf hArenas
      simp only [hzl, hrl, hbl, hol, hcf, hArenas]
    rw [hEq]
    exact DnsResponderStore.StoreGood.frame MI hf s.arenas.stage s.arenas.sections s'.scratch
      (fun st h => ⟨st, h, rfl⟩) (fun rs h => ⟨rs, h, rfl⟩)
  | data =>
    have hrl : s'.records_len = s.records_len := hs (.server .records_len) (by simp [RespInvFld.reads])
    have hrc : s'.arenas.records = s.arenas.records := hs (.server .records) (by simp [RespInvFld.reads])
    have hoc : s'.arenas.octets = s.arenas.octets := hs (.server .octets) (by simp [RespInvFld.reads])
    simpa [RespInvFld.holds, dataOf, recordRows, octetsOf, hrl, hrc, hoc] using hf
  | rows =>
    have hst : s'.arenas.stage = s.arenas.stage := hs (.server .stage) (by simp [RespInvFld.reads])
    have hsc : s'.arenas.sections = s.arenas.sections := hs (.server .sections) (by simp [RespInvFld.reads])
    have hsg : rp'.staged = rp.staged := hs (.reply .staged) (by simp [RespInvFld.reads])
    have han : rp'.answers = rp.answers := hs (.reply .answers) (by simp [RespInvFld.reads])
    have hau : rp'.authorities = rp.authorities := hs (.reply .authorities) (by simp [RespInvFld.reads])
    have hop : rp'.opt = rp.opt := hs (.reply .opt) (by simp [RespInvFld.reads])
    have hgl : rp'.glue = rp.glue := hs (.reply .glue) (by simp [RespInvFld.reads])
    have hex : rp'.extra = rp.extra := hs (.reply .extra) (by simp [RespInvFld.reads])
    have hph : rank ph ≤ rank ph' := hs .phase (by simp [RespInvFld.reads])
    obtain ⟨L, hb, hf', hopen⟩ := hf
    obtain ⟨st, rows, hba⟩ := hb.withHead hsg han hau hop hgl hex
    refine ⟨L, ⟨st, rows, ?_⟩, hf', open_mono hopen hph⟩
    exact { hba with
      stage_ref := hst.symm ▸ hba.stage_ref
      sections_ref := hsc.symm ▸ hba.sections_ref }

/-- Field-indexed frame for `DnsResponderLookupBuilt.Inv`: prove only the
fields whose `reads` intersect `changed`. -/
theorem Inv.frame {MI : responder.Memory M Z R B O S X} {config : responder.Config}
    {held : List Dns.RR} {ph ph' : responder.resolve.Part}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    (h : Inv MI config held ph s rp) (changed : List RespInvPart)
    (same : ∀ p, p ∉ changed → p.Same ph ph' s s' rp rp')
    (rest : ∀ f : RespInvFld, f.Touched changed = true → f.holds MI config held ph' s' rp') :
    Inv MI config held ph' s' rp' :=
  Inv.ofFields fun f =>
    match ht : f.Touched changed with
    | true => rest f ht
    | false => f.frame changed same ht (h.field f)

/-- Discharge `∀ p, p ∉ changed → p.Same ph ph' s s' rp rp'` for updates over
server, reply and phase. -/
macro "resp_inv_same" : tactic =>
  `(tactic| (intro p hp; cases p with
    | server q => cases q <;> simp_all [RespInvPart.Same, RespInvPart.allReply, ServerPart.Same]
    | reply q => cases q <;> simp_all [RespInvPart.Same, RespInvPart.allReply, ReplyPart.Same]
    | phase => simp_all [RespInvPart.Same, RespInvPart.allReply]))

end DnsResponderLookupBuilt
