import Ipv6EncodeSound
import Ipv6EncodeInvert
import Ipv6EncodeConverses
import Ipv6FragmentCfg
import Ipv6FragmentOf

/-! # Every RFC 8200 encoding is a packet `ipv6::valid` takes

`sendable_of_encodes`: the octets of every encoding (`Ipv6Encodes`) for the
node `cfg` are a fixed header, a chain of headers as `ipv6::encode` writes
them and the octets after it, which `Sendable` describes (what
`ipv6::valid` decides). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeComplete

open Ipv6EncodeDefs Ipv6EncodeWalk Ipv6EncodeSend Ipv6EncodeFacts Ipv6EncodeConverses Ipv6EncodeSound

/-- A Hop-by-Hop Options header first, with data `d`. -/
def HbhFirst (hs : List (ip.Extension × Bytes)) (d : Bytes) : Prop :=
  ∃ nh' sp rest, hs = (.HopByHop nh' sp, d) :: rest

theorem if_t' {α : Sort _} {c : Prop} {inst : Decidable c} {a b : α} (h : c) :
    @ite α c inst a b = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem fd_of_seenAfter (s : ipv6.Seen) (os : List Ipv6Option) :
    (seenAfter s os).fragment_data = s.fragment_data ∧ (seenAfter s os).fragment = s.fragment :=
  seenAfter_fragment_data s os

/-- A chain the walk takes without soft errors, whose headers meet
`Ipv6Encodes`'s rules on options, is one `ipv6::headers_valid` takes. -/
theorem seen_of_ok (cfg : Ipv6Config) (pl base : Nat) (body : Bytes) (t : Ipv6Tail) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos nh : Nat) (first : Bool) (s0 : ipv6.Seen),
      ChainOk cfg pl base body t pos nh first hs →
      softs cfg base body pos hs = [] →
      (∀ e ∈ entries cfg base pos hs, ExtRule e) →
      (∀ e ∈ entries cfg base pos hs, ∀ opts, e.ext = .hopByHop opts →
        ∀ l, Ipv6Option.jumboPayload l ∈ opts → l.toNat = pl) →
      (first = true → s0 = seen0) → s0.fragment_data = false →
      ∃ s, hdrsSeen cfg base pl body pos first s0 hs = some s ∧
        (s.fragment_data = true ↔ ∃ q, t = .fragmentData q) ∧
        ((∀ x ∈ hs, kindOf x.1 ≠ 44) → s.fragment = s0.fragment) ∧
        (s0.rsvp = true → s.rsvp = true) ∧ (s0.jumbo = true → s.jumbo = true) ∧
        (∀ d, HbhFirst hs d → first = true →
          (Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ (walkOptions cfg true pos base (pos + 2) d).options →
            s.rsvp = true) ∧
          (∀ l, Ipv6Option.jumboPayload l ∈ (walkOptions cfg true pos base (pos + 2) d).options →
            s.jumbo = true)) := by
  intro hs
  induction hs with
  | nil =>
    intro pos nh first s0 hok _ _ _ _ hfd
    refine ⟨s0, rfl, ?_, fun _ => rfl, id, id, ?_⟩
    · constructor
      · intro h; rw [hfd] at h; cases h
      · rintro ⟨q, hq⟩
        simp only [ChainOk] at hok
        obtain ⟨-, -, -, -, alt⟩ := hok
        rcases alt with ⟨-, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, ht⟩ | ⟨-, -, -, -, ht⟩ <;> rw [ht] at hq <;> cases hq
    · rintro d ⟨_, _, _, h⟩ _; cases h
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro pos nh first s0 hok hso hrules hjl hs0 hfd
    obtain ⟨hk, hsh, hhd, hnext⟩ := hok
    simp only [softs, List.append_eq_nil_iff] at hso
    obtain ⟨hso1, hso2⟩ := hso
    have hrules' : ∀ e ∈ entries cfg base (pos + (headerOctets h d).length) rest, ExtRule e :=
      fun e he => hrules e (by simp [entries, he])
    have hjl' : ∀ e ∈ entries cfg base (pos + (headerOctets h d).length) rest, ∀ opts,
        e.ext = .hopByHop opts → ∀ l, Ipv6Option.jumboPayload l ∈ opts → l.toNat = pl :=
      fun e he => hjl e (by simp [entries, he])
    have hr0 := hrules (entryOf cfg base pos h d) (by simp [entries])
    have hj0 := hjl (entryOf cfg base pos h d) (by simp [entries])
    simp only [hdrsSeen]
    cases h with
    | HopByHop nh' sp =>
      obtain ⟨hfirst, hstop⟩ := hhd
      subst hfirst
      have hs0' := hs0 rfl
      subst hs0'
      simp only [softOf] at hso1
      simp only [fragData, Bool.false_eq_true, ↓reduceIte] at hnext
      have hos : OptsSendable pl seen0 (walkOptions cfg true pos base (pos + 2) d).options :=
        optsSendable_of pl seen0 _ hr0.1 hr0.2 (fun h => by simp [seen0] at h)
          (fun h => by simp [seen0] at h) (fun l hl => hj0 _ rfl l hl)
          (walkOptions_hbh_alert_not_other cfg pos base (pos + 2) d)
      have hh : hdrSeen cfg base pl pos true rest.isEmpty (.HopByHop nh' sp) d body seen0 =
          some (seenAfter seen0 (walkOptions cfg true pos base (pos + 2) d).options) := by
        simp only [hdrSeen]
        rw [if_t' ⟨rfl, hstop, hso1, hos⟩]
      rw [hh]
      simp only
      obtain ⟨s, hs, hfd', hfr, hrs, hju, -⟩ := ih _ nh'.val false _ hnext hso2 hrules' hjl'
        (fun h => by cases h)
        (by rw [(fd_of_seenAfter seen0 (walkOptions cfg true pos base (pos + 2) d).options).1]; rfl)
      refine ⟨s, hs, hfd', fun hk' => ?_, fun h => by simp [seen0] at h, fun h => by simp [seen0] at h,
        fun d' ⟨nh'', sp', rest', heq⟩ _ => ?_⟩
      · rw [hfr (fun y hy => hk' y (by simp [hy])), (fd_of_seenAfter _ _).2]
      · simp only [List.cons.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨-, rfl⟩, -⟩ := heq
        refine ⟨fun hra => hrs ?_, fun l hl => hju ?_⟩
        · exact (seenAfter_rsvp_of seen0 _ hra hr0.1).1
        · exact seenAfter_jumbo_of seen0 _ l hl
    | DestinationOptions nh' sp =>
      have hstop : (walkOptions cfg false pos base (pos + 2) d).stop = none := hhd
      simp only [softOf] at hso1
      simp only [fragData, Bool.false_eq_true, ↓reduceIte] at hnext
      have hdest := walkOptions_dest cfg pos base (pos + 2) d
      have h5 : ∀ x, Ipv6Option.other 5 x ∉ (walkOptions cfg false pos base (pos + 2) d).options := by
        intro x hx
        have := hr0 _ hx
        simp only at this
      have hra0 : ((walkOptions cfg false pos base (pos + 2) d).options.filter
          (fun o => match o with | .routerAlert _ => true | _ => false)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro o ho
        obtain ⟨h1, -⟩ := hdest o ho
        cases o with
        | routerAlert v => exact absurd rfl (h1 v)
        | _ => simp
      have hjp0 : ((walkOptions cfg false pos base (pos + 2) d).options.filter
          (fun o => match o with | .jumboPayload _ => true | _ => false)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro o ho
        obtain ⟨-, h2⟩ := hdest o ho
        cases o with
        | jumboPayload l => exact absurd rfl (h2 l)
        | _ => simp
      have hos : OptsSendable pl s0 (walkOptions cfg false pos base (pos + 2) d).options :=
        optsSendable_of pl s0 _ ((congrArg List.length hra0).trans_le (by simp))
          ((congrArg List.length hjp0).trans_le (by simp))
          (fun _ v hv => (hdest _ hv).1 v rfl) (fun _ l hl => (hdest _ hl).2 l rfl)
          (fun l hl => absurd rfl ((hdest _ hl).2 l)) h5
      have hkeep := seenAfter_keeps s0 _ hdest
      have hh : hdrSeen cfg base pl pos first rest.isEmpty (.DestinationOptions nh' sp) d body s0 =
          some s0 := by
        simp only [hdrSeen]
        rw [if_t' ⟨hstop, hso1, hos⟩, hkeep]
      rw [hh]
      simp only
      obtain ⟨s, hs, hfd', hfr, hrs, hju, -⟩ := ih _ nh'.val false s0 hnext hso2 hrules' hjl'
        (fun h => by cases h) hfd
      refine ⟨s, hs, hfd', fun hk' => hfr (fun y hy => hk' y (by simp [hy])), hrs, hju,
        fun d' ⟨_, _, _, heq⟩ _ => by cases heq⟩
    | Routing nh' rt sl sp =>
      have hsl : sl.val = 0 := hhd
      simp only [fragData, Bool.false_eq_true, ↓reduceIte] at hnext
      have hh : hdrSeen cfg base pl pos first rest.isEmpty (.Routing nh' rt sl sp) d body s0 =
          some s0 := by
        simp only [hdrSeen]; rw [if_t' hsl]
      rw [hh]
      simp only
      obtain ⟨s, hs, hfd', hfr, hrs, hju, -⟩ := ih _ nh'.val false s0 hnext hso2 hrules' hjl'
        (fun h => by cases h) hfd
      refine ⟨s, hs, hfd', fun hk' => hfr (fun y hy => hk' y (by simp [hy])), hrs, hju,
        fun d' ⟨_, _, _, heq⟩ _ => by cases heq⟩
    | Fragment nh' o m i =>
      obtain ⟨hpl, hn0, hdata⟩ := hhd
      by_cases hatom : o.val = 0 ∧ m = false
      · have hfdh : fragData (.Fragment nh' o m i) = false := by simp [fragData, hatom.1, hatom.2]
        rw [hfdh] at hnext
        simp only [Bool.false_eq_true, ↓reduceIte] at hnext
        have hh : hdrSeen cfg base pl pos first rest.isEmpty (.Fragment nh' o m i) d body s0 =
            some { s0 with fragment := true, fragment_data := false } := by
          simp only [hdrSeen]
          rw [if_t' ⟨hpl, hn0, fun hna => absurd hatom hna⟩]
          simp [hatom.1, hatom.2]
        rw [hh]
        simp only
        obtain ⟨s, hs, hfd', -, hrs, hju, -⟩ := ih _ nh'.val false
          { s0 with fragment := true, fragment_data := false } hnext hso2 hrules' hjl'
          (fun h => by cases h) rfl
        refine ⟨s, hs, hfd', fun hk' => absurd rfl (hk' (.Fragment nh' o m i, d) (by simp)), hrs, hju,
          fun d' ⟨_, _, _, heq⟩ _ => by cases heq⟩
      · have hfdh : fragData (.Fragment nh' o m i) = true := by
          simp only [fragData]; cases m <;> simp_all
        rw [hfdh] at hnext
        simp only [↓reduceIte] at hnext
        obtain ⟨hr, ht⟩ := hnext
        subst hr
        subst ht
        obtain ⟨-, hal, hlim⟩ := hdata hatom
        have hd : d = [] := hsh.2
        subst hd
        have hcc : o.val = 0 → chainComplete cfg nh'.val body = true := by
          intro h0
          have hm : m = true := by cases m <;> simp_all
          simp only [softOf, List.isEmpty_nil] at hso1
          by_contra hc
          have hcf : chainComplete cfg nh'.val body = false := by simpa using hc
          simp [h0, hm, hcf] at hso1
        have hh : hdrSeen cfg base pl pos first ([] : List (ip.Extension × Bytes)).isEmpty (.Fragment nh' o m i) [] body s0 =
            some { s0 with fragment := true, fragment_data := true } := by
          simp only [hdrSeen]
          rw [if_t' ⟨hpl, hn0, fun _ => ⟨rfl, hal, hlim, hcc⟩⟩]
          simp only [Option.some.injEq]
          congr 1
        rw [hh]
        simp only [hdrsSeen]
        refine ⟨_, rfl, by simp, fun hk' => absurd rfl (hk' (.Fragment nh' o m i, []) (by simp)),
          id, id, fun d' ⟨_, _, _, heq⟩ _ => by cases heq⟩
    | Authentication _ _ _ _ => simp [HeaderOk] at hhd

end Ipv6EncodeComplete

namespace Ipv6EncodeComplete
open Ipv6EncodeDefs Ipv6EncodeWalk Ipv6EncodeSend Ipv6EncodeFacts Ipv6EncodeConverses Ipv6EncodeSound

theorem softs_nm (cfg : Ipv6Config) (base : Nat) (body : Bytes) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos : Nat), ∀ e ∈ softs cfg base body pos hs,
      e.mandatory = false := by
  intro hs
  induction hs with
  | nil => intro pos e he; simp [softs] at he
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro pos e he
    simp only [softs, List.mem_append] at he
    rcases he with he | he
    · cases h with
      | HopByHop _ _ => exact Ipv6FragmentCfg.walkOptions_soft_nm cfg true pos base d (pos + 2) e he
      | DestinationOptions _ _ => exact Ipv6FragmentCfg.walkOptions_soft_nm cfg false pos base d (pos + 2) e he
      | Fragment _ _ _ _ =>
        simp only [softOf] at he
        split at he
        · simp at he; subst he; rfl
        · simp at he
      | Routing _ _ _ _ => simp [softOf] at he
      | Authentication _ _ _ _ => simp [softOf] at he
    · exact ih _ e he

/-- Only the first header is Hop-by-Hop Options. -/
theorem entries_hbh (cfg : Ipv6Config) (pl base : Nat) (body : Bytes) (t : Ipv6Tail) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos nh : Nat) (first : Bool),
      ChainOk cfg pl base body t pos nh first hs →
      ∀ e ∈ entries cfg base pos hs, ∀ opts, e.ext = .hopByHop opts →
        first = true ∧ ∃ nh' sp d rest, hs = (.HopByHop nh' sp, d) :: rest ∧
          opts = (walkOptions cfg true pos base (pos + 2) d).options := by
  intro hs
  induction hs with
  | nil => intro _ _ _ _ e he; simp [entries] at he
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro pos nh first hok e he opts hext
    obtain ⟨hk, hsh, hhd, hnext⟩ := hok
    simp only [entries, List.mem_cons] at he
    rcases he with rfl | he
    · cases h with
      | HopByHop nh' sp =>
        simp only [entryOf, Ipv6Ext.hopByHop.injEq] at hext
        exact ⟨hhd.1, nh', sp, d, rest, rfl, hext.symm⟩
      | DestinationOptions _ _ => simp [entryOf] at hext
      | Routing _ _ _ _ => simp [entryOf] at hext
      | Fragment _ _ _ _ => simp [entryOf] at hext
      | Authentication _ _ _ _ => simp [entryOf] at hext
    · exfalso
      split at hnext
      · obtain ⟨hr, -⟩ := hnext
        subst hr
        simp [entries] at he
      · obtain ⟨h1, -⟩ := ih _ _ false hnext e he opts hext
        cases h1

/-- A chain the walk goes through without ending at a fragment's data ends
where `TailOk` says. -/
theorem chainOk_tail (cfg : Ipv6Config) (pl base : Nat) (body : Bytes) (t : Ipv6Tail) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos nh : Nat) (first : Bool),
      ChainOk cfg pl base body t pos nh first hs → (¬ ∃ q, t = .fragmentData q) →
      TailOk cfg (after nh hs) (pos + (chainOctets hs).length) body t := by
  intro hs
  induction hs with
  | nil =>
    intro pos nh first hok _
    simp only [ChainOk] at hok
    simpa [after, chainOctets] using hok
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro pos nh first hok hnf
    obtain ⟨-, -, -, hnext⟩ := hok
    split at hnext
    · exact absurd ⟨_, hnext.2⟩ hnf
    · have := ih _ _ false hnext hnf
      simp only [after, chainOctets, List.length_append]
      rw [← Nat.add_assoc]; exact this

theorem firstJumbo_mem : ∀ (opts : List Ipv6Option) (l : BitVec 32),
    firstJumbo opts = some l → Ipv6Option.jumboPayload l ∈ opts := by
  intro opts
  induction opts with
  | nil => intro l h; simp [firstJumbo] at h
  | cons o rest ih =>
    intro l h
    cases o with
    | jumboPayload l' => simp only [firstJumbo, Option.some.injEq] at h; subst h; simp
    | pad1 => exact List.mem_cons_of_mem _ (ih l (by simpa [firstJumbo] using h))
    | padN _ => exact List.mem_cons_of_mem _ (ih l (by simpa [firstJumbo] using h))
    | routerAlert _ => exact List.mem_cons_of_mem _ (ih l (by simpa [firstJumbo] using h))
    | other _ _ => exact List.mem_cons_of_mem _ (ih l (by simpa [firstJumbo] using h))

end Ipv6EncodeComplete

namespace Ipv6EncodeComplete
open Ipv6EncodeDefs Ipv6EncodeWalk Ipv6EncodeSend Ipv6EncodeFacts Ipv6EncodeConverses Ipv6EncodeSound

/-- **Every encoding is a packet `ipv6::valid` takes.** -/
theorem sendable_of_encodes (cfg : Ipv6Config) (q : Ipv6Packet) (b : Bytes)
    (henc : Ipv6Encodes cfg q b) :
    ∃ (hs : List (ip.Extension × Bytes)) (body : Bytes),
      b.length = 40 + ((chainOctets hs).length + body.length) ∧
      b.drop 40 = chainOctets hs ++ body ∧ v6Version b = 6 ∧
      v6PayloadLength b = (if 65535 < (chainOctets hs).length + body.length then 0
        else (chainOctets hs).length + body.length) ∧
      Linked (v6NextHeader b) hs ∧ (∀ x ∈ hs, Shaped x.1 x.2) ∧
      Sendable cfg (if 65535 < (chainOctets hs).length + body.length then 0
        else (chainOctets hs).length + body.length)
        ((chainOctets hs).length + body.length) (v6NextHeader b) hs body := by
  obtain ⟨hvalid, hlen, hmean, hjf, hrsvp, hrules, hah, hesp, hfrag⟩ := henc
  -- the meaning, and the walk it is read from
  unfold ipv6Meaning at hmean
  split at hmean
  case isFalse => cases hmean
  rename_i hc
  obtain ⟨h40, hfit, hver⟩ := hc
  cases hres : (ipv6Walk cfg.withIpsec b).result with
  | error es => rw [hres] at hmean; cases hmean
  | ok t =>
  rw [hres] at hmean
  simp only [Option.some.injEq] at hmean
  subst hmean
  set pl := v6PacketPayloadLength b with hpl
  set base := v6PayloadLength b with hbase
  have hspecial : ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) := by
    intro hc
    unfold ipv6Walk at hres
    rw [if_t hc] at hres
    split at hres
    · simp at hres
    · split at hres
      · simp at hres
      · dsimp only at hres; split at hres <;> simp at hres
  have hW : ipv6Walk cfg.withIpsec b = walkChain cfg.withIpsec pl (v6NextHeader b) 6 true 40 (v6Payload b) base := by
    unfold ipv6Walk; rw [if_f hspecial]
  -- the reserved fields of the Fragment headers, over the payload
  have hplen : (v6Payload b).length = pl := by
    unfold v6Payload slice; simp; omega
  have hfr : ∀ e ∈ (walkChain cfg.withIpsec pl (v6NextHeader b) 6 true 40 (v6Payload b) base).exts,
      ∀ o m i, e.ext = .fragment o m i →
        byteAt (v6Payload b) (e.pos - 40 + 1) = 0 ∧ (be16 (v6Payload b) (e.pos - 40 + 2) / 2) % 4 = 0 := by
    intro e he o m i hext
    obtain ⟨hp1, hp2, -⟩ := Ipv6Fragment.walkChain_fragment_ident cfg.withIpsec pl base _ _ _ _ _ e he o m i hext
    have hq := hfrag e (by simp only; rw [hW]; exact he) o m i hext
    have hv : v6Payload b = (b.drop 40).take pl := rfl
    rw [hv, Ipv6FragmentOf.byteAt_take'' _ _ _ (by omega), Ipv6Write.be16_eq,
      Ipv6FragmentOf.byteAt_take'' _ _ _ (by omega), Ipv6FragmentOf.byteAt_take'' _ _ _ (by omega),
      Ipv6Write.byteAt_drop, Ipv6Write.byteAt_drop, Ipv6Write.byteAt_drop,
      show 40 + (e.pos - 40 + 1) = e.pos + 1 by omega, show 40 + (e.pos - 40 + 2) = e.pos + 2 by omega,
      show e.pos - 40 + 2 + 1 = e.pos - 40 + 3 by omega, show 40 + (e.pos - 40 + 3) = e.pos + 2 + 1 by omega,
      ← Ipv6Write.be16_eq]
    exact hq
  obtain ⟨hs, body, hl, hlink, hshape, hok, hoff⟩ :=
    Ipv6EncodeInvert.invert_walk cfg pl base t (v6Payload b) (v6NextHeader b) 6 40 true
      (by rw [← hW]; exact hres) hfr
  have hwalk := walk_chain cfg pl base body t hs 40 (v6NextHeader b) 6 true hok
  rw [← hl] at hwalk
  have hpay : pl = (chainOctets hs).length + body.length := by
    rw [← hplen, hl]; simp
  have hdrop : b.drop 40 = chainOctets hs ++ body := by
    rw [← hl]
    unfold v6Payload slice
    exact (List.take_of_length_le (by simp; omega)).symm
  have hex : (ipv6Walk cfg.withIpsec b).exts = entries cfg base 40 hs := by rw [hW, hwalk]
  -- no soft error
  have hsoft : softs cfg base body 40 hs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have hm := softs_nm cfg base body hs 40 e he
    apply hvalid e
    have hne1 : e ≠ .truncated := by intro h; subst h; simp [Ipv6Error.mandatory] at hm
    have hne2 : e ≠ .badVersion := by intro h; subst h; simp [Ipv6Error.mandatory] at hm
    unfold Ipv6HasError
    split
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · refine ⟨h40, hver, Or.inr ⟨hfit, Or.inl ?_⟩⟩
      rw [hW, hwalk]; exact he
  -- the Payload Length field
  have hfield : base = if 65535 < pl then 0 else pl := by
    have hb16 : base < 65536 := by rw [hbase]; exact FictionetSpec.Ip.Witness.be16_lt b 4
    by_cases hb0 : base = 0
    · have hpl0 : pl = ((v6ValidJumboField b).map Prod.snd).getD 0 := by
        rw [hpl]; unfold v6PacketPayloadLength; rw [← hbase, if_t hb0]
      cases hv : v6ValidJumboField b with
      | none => rw [hv] at hpl0; simp at hpl0; rw [hb0, hpl0]; simp
      | some x =>
        rw [hv] at hpl0
        simp only [Option.map_some, Option.getD_some] at hpl0
        have hx : 65535 < x.2 := by
          unfold v6ValidJumboField at hv
          rcases Option.filter_eq_some_iff.mp hv with ⟨-, h⟩
          simpa using h
        rw [hb0, hpl0, if_t hx]
    · have : pl = base := by
        rw [hpl]; unfold v6PacketPayloadLength; rw [← hbase, if_f hb0]
      rw [this, if_f (by omega)]
  -- the Hop-by-Hop header's Jumbo Payload option carries the payload's length
  have hjl : ∀ e ∈ entries cfg base 40 hs, ∀ opts, e.ext = .hopByHop opts →
      ∀ l, Ipv6Option.jumboPayload l ∈ opts → l.toNat = pl := by
    intro e he opts hext l hl'
    obtain ⟨-, nh', sp, d, rest, hhs, hopts⟩ := entries_hbh cfg pl base body t hs 40 _ true hok e he opts hext
    have hr := hrules e (by rw [hex]; exact he)
    rw [hext] at hr
    have hfirstJ := jumbo_mem_first opts l hl' hr.2
    rw [hopts] at hfirstJ
    obtain ⟨hbig, hb0⟩ := firstJumbo_walk cfg 40 base 42 d (by
      have hok' := hok; rw [hhs] at hok'; exact hok'.2.2.1.2) l hfirstJ
    have hk : v6NextHeader b = 0 := by
      have := hlink; rw [hhs] at this; have h := this.1; simp [kindOf] at h; omega
    have hjfd := jumbo_field_hbh b nh' sp d (chainOctets rest ++ body)
      (by rw [hdrop, hhs]; simp [chainOctets, List.append_assoc]) (hshape (.HopByHop nh' sp, d) (by rw [hhs]; simp)) hk h40
    have hfind := find_jumbo_walk cfg 40 base 42 d (by
      have hok' := hok; rw [hhs] at hok'; exact hok'.2.2.1.2)
    rw [hfirstJ] at hfind
    cases hf : findJumboPayload 42 d with
    | none => rw [hf] at hfind; simp at hfind
    | some x =>
      rw [hf] at hfind
      simp only [Option.map_some, Option.some.injEq] at hfind
      have hval : v6ValidJumboField b = some x := by
        unfold v6ValidJumboField
        rw [hjfd, hf]
        simp [hfind, hbig]
      rw [hpl]; unfold v6PacketPayloadLength
      rw [← hbase, if_t hb0, hval]
      simp [hfind]
  obtain ⟨s, hseen, hfdiff, hfrag0, -, -, hhbh⟩ := seen_of_ok cfg pl base body t hs 40 (v6NextHeader b)
    true seen0 hok hsoft (fun e he => hrules e (by rw [hex]; exact he)) hjl (fun _ => rfl) rfl
  have hbody : slice b t.offset (40 + pl - t.offset) = body := by
    rw [hoff]
    simp only [slice]
    have hd2 : b.drop (40 + (chainOctets hs).length) = body := by
      rw [← List.drop_drop, hdrop]; simp
    rw [hd2]
    exact List.take_of_length_le (by omega)
  have hfield' : v6PayloadLength b = (if 65535 < (chainOctets hs).length + body.length then 0
      else (chainOctets hs).length + body.length) := by
    rw [← hbase, hfield, hpay]
  have hseen' : hdrsSeen cfg (if 65535 < (chainOctets hs).length + body.length then 0
      else (chainOctets hs).length + body.length) ((chainOctets hs).length + body.length) body 40 true
      seen0 hs = some s := by
    rw [← hfield', ← hbase, ← hpay]; exact hseen
  refine ⟨hs, body, by omega, hdrop, hver, hfield', hlink, hshape, s, hseen', ?_, ?_⟩
  · -- what follows the chain
    intro hfd
    have hnf : ¬ ∃ q, t = .fragmentData q := fun h => by
      have := hfdiff.mpr h; rw [hfd] at this; cases this
    obtain ⟨n0, n43, n44, n60, alt⟩ := chainOk_tail cfg pl base body t hs 40 _ true hok hnf
    refine ⟨n0, n43, n44, n60, ?_⟩
    rcases alt with ⟨h59, -⟩ | ⟨h51, -, ht⟩ | ⟨h50, -, ht⟩ | ⟨h59, h51, h50, hu, ht⟩
    · exact Or.inl h59
    · obtain ⟨a, ha⟩ := hah _ (by rw [ht]; rfl)
      simp only [hbody] at ha
      exact Or.inr (Or.inl ⟨h51, a, ha⟩)
    · obtain ⟨x, hx⟩ := hesp _ (by rw [ht])
      simp only [hbody] at hx
      exact Or.inr (Or.inr (Or.inl ⟨h50, x, hx⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨h59, h51, h50, hu, fun h46 => ?_⟩))
      obtain ⟨e, he, opts, hext, hra⟩ := hrsvp _ (by simp only; rw [ht, h46])
      rw [hex] at he
      obtain ⟨-, nh', sp, d, rest, hhs, hopts⟩ := entries_hbh cfg pl base body t hs 40 _ true hok e he opts hext
      exact (hhbh d ⟨nh', sp, rest, hhs⟩ rfl).1 (by rw [← hopts]; exact hra rfl)
  · -- a jumbogram
    intro hbig
    rw [← hpay] at hbig
    have hb0 : base = 0 := by rw [hfield, if_t hbig]
    -- its Jumbo Payload option, in Hop-by-Hop Options first
    have hvj : v6ValidJumboField b ≠ none := by
      intro hn
      have : pl = 0 := by rw [hpl]; unfold v6PacketPayloadLength; rw [← hbase, if_t hb0, hn]; rfl
      omega
    have hk : v6NextHeader b = 0 := by
      by_contra hk
      apply hvj
      unfold v6ValidJumboField v6JumboField
      rw [if_f (fun h => hk h.1)]; rfl
    have hjne : v6JumboField b ≠ none := by
      intro hn; apply hvj; unfold v6ValidJumboField; rw [hn]; rfl
    obtain ⟨nh', sp, d, rest, hhs⟩ : ∃ nh' sp d rest, hs = (.HopByHop nh' sp, d) :: rest := by
      cases hs with
      | nil =>
        exfalso
        have := hok
        simp only [ChainOk, TailOk] at this
        exact this.1 hk
      | cons x rest =>
        obtain ⟨h, d⟩ := x
        have hk' := hlink.1
        cases h with
        | HopByHop nh' sp => exact ⟨nh', sp, d, rest, rfl⟩
        | _ => simp [kindOf] at hk'; omega
    have hstop : (walkOptions cfg true 40 base 42 d).stop = none := by
      have hok' := hok; rw [hhs] at hok'; exact hok'.2.2.1.2
    have hjfd := jumbo_field_hbh b nh' sp d (chainOctets rest ++ body)
      (by rw [hdrop, hhs]; simp [chainOctets, List.append_assoc]) (hshape (.HopByHop nh' sp, d) (by rw [hhs]; simp)) hk h40
    have hfind := find_jumbo_walk cfg 40 base 42 d hstop
    obtain ⟨l, hl'⟩ : ∃ l, firstJumbo (walkOptions cfg true 40 base 42 d).options = some l := by
      cases hc : firstJumbo (walkOptions cfg true 40 base 42 d).options with
      | some l => exact ⟨l, rfl⟩
      | none =>
        rw [hc] at hfind
        cases hf : findJumboPayload 42 d with
        | none => exact absurd (by rw [hjfd, hf]) hjne
        | some x => rw [hf] at hfind; simp at hfind
    have hjm := (hhbh d ⟨nh', sp, rest, hhs⟩ rfl).2 l (firstJumbo_mem _ l hl')
    -- no Fragment header
    have hnofrag : ∀ x ∈ hs, kindOf x.1 ≠ 44 := by
      intro x hx hx44
      have h1 := chainHasFragment_of_frag body hs (v6NextHeader b) hlink hshape ⟨x, hx, hx44⟩
      have h2 := hjf hjne
      have hv : v6Payload b = chainOctets hs ++ body := hl
      rw [hv, h1] at h2
      cases h2
    have hf0 := hfrag0 hnofrag
    have hchf := hjf hjne
    rw [show v6Payload b = chainOctets hs ++ body from hl,
      chainHasFragment_chain body hs _ hlink hshape hnofrag] at hchf
    refine ⟨hjm, by rw [hf0]; rfl, fun ⟨h51, hc⟩ => ?_⟩
    rw [h51, hc] at hchf
    cases hchf

end Ipv6EncodeComplete
