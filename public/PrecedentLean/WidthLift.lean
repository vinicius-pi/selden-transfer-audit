import PrecedentLean.WidthOneRealization
import PrecedentLean.FiniteCapacity

namespace PrecedentLean.WidthLift
open PrecedentGames BoundedWidthGames

abbrev Id (α : Type) := Sum α Nat
private def plain (x : Factor α) : Factor (Id α) := ⟨.inl x.id,x.side⟩
private def pin (i : Nat) (s : Side) : Factor (Id α) := ⟨.inr i,s⟩
private def pads (n : Nat) (s : Side) : Scenario (Id α) := (List.range n).map (pin · s)

private theorem pin_mem {i n : Nat} {s t : Side} :
    pin (α := α) i s ∈ pads n t ↔ i < n ∧ s = t := by
  simp [pads,pin,List.mem_map]
  constructor
  · rintro ⟨a,ha,e,rfl⟩; exact ⟨e ▸ ha,rfl⟩
  · rintro ⟨hi,rfl⟩; exact ⟨i,hi,rfl,rfl⟩

private theorem plain_pads {x : Factor α} {n s} : plain x ∉ pads n s := by
  simp [plain,pads,pin,List.mem_map]

private theorem plain_map {x : Factor α} {X : Scenario α} : plain x ∈ X.map plain ↔ x ∈ X := by
  have inj {x y : Factor α} : plain x = plain y ↔ x = y := by cases x; cases y; simp [plain]
  simp [List.mem_map,inj]

/-- Parameter n adds n compulsory citations to a singleton, giving court cap n+1.
    The extra pin on each side occurs in filings and in the global guard ratios. -/
def facts (n : Nat) (X : Scenario α) : Scenario (Id α) :=
  X.map plain ++ pads (n+1) .plaintiff ++ pads (n+1) .defendant

def filing (n : Nat) (f : Filing α) : Filing (Id α) := ⟨f.id,facts n f.scenario⟩

private theorem plain_facts {x : Factor α} {n X} : plain x ∈ facts n X ↔ x ∈ X := by
  simp [facts,plain_pads,plain_map]

private theorem pin_facts {i n : Nat} {s} {X : Scenario α} :
    pin i s ∈ facts n X ↔ i ≤ n := by
  have no : pin i s ∉ X.map plain := by simp [List.mem_map,pin,plain]
  cases s <;> simp [facts,no,pin_mem,Nat.lt_succ_iff]

private theorem pads_facts {n s} {X : Scenario α} {l : Nat} (h : l ≤ n+1) :
    pads l s ⊆ facts n X := by
  intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact pin_facts.mpr (by have := List.mem_range.mp hi; omega)

def ruling (n : Nat) (c : Case α) : Case (Id α) where
  name := c.name
  outcome := c.outcome
  facts := facts n c.facts
  ratio := pads n c.outcome ++ c.ratio.map plain
  ratio_nonempty := by simp [c.ratio_nonempty]
  ratio_in_facts := by
    intro x hx; rcases List.mem_append.mp hx with h|h
    · exact pads_facts (Nat.le_succ _) h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact plain_facts.mpr (c.ratio_in_facts _ hy)
  ratio_polarity := by
    intro x hx; rcases List.mem_append.mp hx with h|h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h; exact c.ratio_polarity y hy

/-- Represents every ordering of a padded ratio by its membership relation. -/
structure Rep (n : Nat) (c : Case α) (r : Case (Id α)) : Prop where
  name : r.name = c.name
  scenario : r.facts = facts n c.facts
  outcome : r.outcome = c.outcome
  ratio : r.ratio.Perm (ruling n c).ratio

private theorem canonical (n : Nat) (c : Case α) : Rep n c (ruling n c) :=
  ⟨rfl,rfl,rfl,.refl _⟩

private theorem covered {n c r} (rel : Rep (α := α) n c r) (X : Scenario α) :
    SubFactors r.ratio (facts n X) ↔ SubFactors c.ratio X := by
  constructor
  · intro h x hx
    exact plain_facts.mp (h _ (rel.ratio.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩))))
  · intro h x hx
    rcases List.mem_append.mp (rel.ratio.mem_iff.mp hx) with p|o
    · exact pads_facts (Nat.le_succ _) p
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp o; exact plain_facts.mpr (h z hz)

theorem conflict_iff {n a b r t} (ar : Rep (α := α) n a r) (bt : Rep n b t) :
    PairwiseConflict r t ↔ PairwiseConflict a b := by
  simp only [PairwiseConflict,ar.outcome,bt.outcome,ar.scenario,bt.scenario,covered ar,covered bt]

theorem supports_iff {n c r} (rel : Rep (α := α) n c r) (q : Scenario α) (s : Side) :
    Supports r (facts n q) s ↔ Supports c q s := by
  simp only [Supports,rel.outcome,covered rel,rel.scenario]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  constructor
  · intro h x hx
    have ⟨hq,hs⟩ : x ∈ q ∧ x.side = s.flip := by simpa [Scenario.forSide] using hx
    exact plain_facts.mp (h (plain x) (List.mem_filter.mpr ⟨plain_facts.mpr hq,by simpa [plain] using hs⟩))
  · intro h x hx
    have ⟨hq,hs⟩ : x ∈ facts n q ∧ x.side = s.flip := by simpa [Scenario.forSide] using hx
    obtain ⟨id,t⟩ := x; cases id with
    | inl i =>
      let z : Factor α := ⟨i,t⟩
      exact plain_facts.mpr (h z (List.mem_filter.mpr ⟨(plain_facts (x := z)).mp hq,by simpa [z] using hs⟩))
    | inr i => exact pin_facts.mpr ((pin_facts (i := i) (s := t)).mp hq)

variable [DecidableEq α]

private def guardCase (n : Nat) (U : Scenario α) (s : Side) (i : Nat) : Case (Id α) where
  name := String.ofList []
  outcome := s
  facts := (facts n U).filter (fun x => x != pin i s.flip)
  ratio := pads (n+1) s
  ratio_nonempty := by simp [pads]
  ratio_polarity := by intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl
  ratio_in_facts := by
    intro x hx; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    refine List.mem_filter.mpr ⟨pin_facts.mpr (by have := List.mem_range.mp hj; omega),?_⟩
    cases s <;> simp [pin,Side.flip]

def guards (n : Nat) (U : Scenario α) := (List.range n).flatMap fun i =>
  [guardCase n U .plaintiff i,guardCase n U .defendant i]

private theorem guard_mem {n U} {g : Case (Id α)} : g ∈ guards n U ↔
    ∃ i < n, ∃ s, g = guardCase n U s i := by
  simp only [guards,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,hi,l|r⟩
    · exact ⟨i,hi,_,l⟩
    · exact ⟨i,hi,_,r⟩
  · rintro ⟨i,hi,s,rfl⟩; exact ⟨i,hi,by cases s <;> simp⟩

private theorem excluded {n U s i} : pin (α := α) i s.flip ∉ (guardCase n U s i).facts := by
  simp [guardCase]

private theorem guard_free {n c r} (rel : Rep (α := α) n c r) {g U} (hg : g ∈ guards n U) :
    ¬PairwiseConflict r g := by
  obtain ⟨i,hi,s,rfl⟩ := guard_mem.mp hg
  intro conf
  have side : c.outcome = s.flip := rel.outcome ▸ conf.1
  exact excluded (conf.2.1 _ (rel.ratio.mem_iff.mpr (List.mem_append_left _ (pin_mem.mpr ⟨hi,side.symm⟩))))

private theorem guard_pair {n U} {g h : Case (Id α)} (hg : g ∈ guards n U) (hh : h ∈ guards n U) :
    ¬PairwiseConflict g h := by
  obtain ⟨i,_,s,rfl⟩ := guard_mem.mp hg
  obtain ⟨j,hj,t,rfl⟩ := guard_mem.mp hh
  intro conf
  exact excluded (conf.2.1 _ (pin_mem.mpr ⟨by omega,conf.1.symm⟩))

private theorem guard_support {n U} {g : Case (Id α)} (hg : g ∈ guards n U) (q : Scenario α) (s : Side) :
    ¬ Supports g (facts n q) s := by
  obtain ⟨i,hi,t,rfl⟩ := guard_mem.mp hg
  rintro ⟨o,_,sub⟩
  change t = s at o; subst s
  exact excluded (sub _ (List.mem_filter.mpr ⟨pin_facts.mpr (Nat.le_of_lt hi),by simp [pin]⟩))

omit [DecidableEq α] in
private theorem flip_conf {a b : Case α} (c : PairwiseConflict a b) : PairwiseConflict b a :=
  ⟨by rw [c.1,Side.flip_flip],c.2.2,c.2.1⟩

def docket (n : Nat) (U : Scenario α) (G : CaseBase α) :=
  G.map (ruling n) ++ guards n U

/-- Every source case has an image, and the only extra cases are the pinning guards. -/
private structure Aligned (n : Nat) (U : Scenario α) (G : CaseBase α) (H : CaseBase (Id α)) : Prop where
  forward : ∀ c ∈ G, ∃ r ∈ H, Rep n c r
  backward : ∀ r ∈ H, r ∈ guards n U ∨ ∃ c ∈ G, Rep n c r
  pins : guards n U ⊆ H

private theorem initial (n : Nat) (U : Scenario α) (G : CaseBase α) :
    Aligned n U G (docket n U G) := by
  refine ⟨fun c hc => ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),canonical ..⟩,?_,
    fun _ h => List.mem_append_right _ h⟩
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h; exact .inr ⟨c,hc,canonical ..⟩
  · exact .inl h

private theorem extend {n U G H c r} (a : Aligned (α := α) n U G H) (rel : Rep n c r) :
    Aligned n U (c :: G) (r :: H) := by
  refine ⟨?_,?_,fun x hx => List.mem_cons_of_mem _ (a.pins hx)⟩
  · intro d hd; rcases List.mem_cons.mp hd with rfl|h
    · exact ⟨_,List.mem_cons_self,rel⟩
    · obtain ⟨t,ht,e⟩ := a.forward _ h; exact ⟨t,List.mem_cons_of_mem _ ht,e⟩
  · intro t ht; rcases List.mem_cons.mp ht with rfl|h
    · exact .inr ⟨_,List.mem_cons_self,rel⟩
    · rcases a.backward _ h with hg|⟨d,hd,e⟩
      · exact .inl hg
      · exact .inr ⟨_,List.mem_cons_of_mem _ hd,e⟩

private theorem consistency {n U G H} (a : Aligned (α := α) n U G H) :
    Consistent H ↔ Consistent G := by
  constructor
  · intro ok bad
    obtain ⟨c,hc,d,hd,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    obtain ⟨r,hr,cr⟩ := a.forward _ hc
    obtain ⟨t,ht,dt⟩ := a.forward _ hd
    exact ok ((inconsistent_iff_pairwise_conflict _).mpr ⟨r,hr,t,ht,(conflict_iff cr dt).mpr conf⟩)
  · intro ok bad
    obtain ⟨r,hr,t,ht,conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
    rcases a.backward _ hr with rg|⟨c,hc,cr⟩ <;> rcases a.backward _ ht with tg|⟨d,hd,dt⟩
    · exact guard_pair rg tg conf
    · exact guard_free dt rg (flip_conf conf)
    · exact guard_free cr tg conf
    · exact ok ((inconsistent_iff_pairwise_conflict _).mpr ⟨c,hc,d,hd,(conflict_iff cr dt).mp conf⟩)

private theorem forced {n U G H} (a : Aligned (α := α) n U G H) (ok : Consistent G) (q s) :
    ParaForced H (facts n q) s ↔ ParaForced G q s := by
  rw [paraForced_conservative_extension _ ((consistency a).mpr ok),paraForced_conservative_extension _ ok]
  constructor
  · rintro ⟨r,hr,sup⟩
    rcases a.backward _ hr with hg|⟨c,hc,rel⟩
    · exact False.elim (guard_support hg q s sup)
    · exact ⟨c,hc,(supports_iff rel q s).mp sup⟩
  · rintro ⟨c,hc,sup⟩; obtain ⟨r,hr,rel⟩ := a.forward _ hc
    exact ⟨r,hr,(supports_iff rel q s).mpr sup⟩

/-- In each filing, at least one historical ratio of either specified polarity applies.
    This is the condition preventing a court from citing padding factors alone. -/
def Anchored (G : CaseBase α) (f : Filing α) : Prop :=
  ∀ s, ∃ c ∈ G, c.outcome = s ∧ SubFactors c.ratio f.scenario

private theorem pins_needed {n U G H f r} (a : Aligned (α := α) n U G H)
    (inside : f.scenario ⊆ U) (ok : Consistent H) (legal : LegalReply H (filing n f) r) :
    pads n r.outcome ⊆ r.ratio := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have bound := List.mem_range.mp hi
  let g := guardCase n U r.outcome.flip i
  have member : g ∈ H := a.pins (guard_mem.mpr ⟨i,bound,_,rfl⟩)
  if h : pin i r.outcome ∈ r.ratio then exact h else
    apply False.elim ((WidthOne.cons_iff ok r).mp legal.2 g member ?_)
    refine ⟨(Side.flip_flip _).symm,?_,?_⟩
    · intro y hY
      have present : y ∈ facts n f.scenario := by change y ∈ (filing n f).scenario; rw [←legal.1.2]; exact r.ratio_in_facts y hY
      have inU : y ∈ facts n U := by
        obtain ⟨id,t⟩ := y; cases id with
        | inl j =>
          let z : Factor α := ⟨j,t⟩
          exact plain_facts.mpr (inside ((plain_facts (x := z)).mp present))
        | inr j => exact pin_facts.mpr ((pin_facts (i := j) (s := t)).mp present)
      refine List.mem_filter.mpr ⟨inU,?_⟩
      simp only [Side.flip_flip,bne_iff_ne]
      exact fun eq => h (eq ▸ hY)
    · rw [legal.1.2]; exact pads_facts (Nat.le_refl _)

private theorem ordinary_needed {n U G H f r} (a : Aligned (α := α) n U G H)
    (old : Anchored G f) (ok : Consistent H) (legal : LegalReply H (filing n f) r) :
    ∃ x, x ∈ f.scenario ∧ plain x ∈ r.ratio := by
  by_cases existsPlain : ∃ x ∈ f.scenario, plain x ∈ r.ratio
  · exact existsPlain
  obtain ⟨c,hc,oc,sub⟩ := old r.outcome.flip
  obtain ⟨t,ht,rel⟩ := a.forward _ hc
  apply False.elim ((WidthOne.cons_iff ok r).mp legal.2 t ht ?_)
  refine ⟨by rw [rel.outcome,oc,Side.flip_flip],?_,?_⟩
  · intro y hy
    have present : y ∈ facts n f.scenario := by change y ∈ (filing n f).scenario; rw [←legal.1.2]; exact r.ratio_in_facts y hy
    rw [rel.scenario]; obtain ⟨id,s⟩ := y; cases id with
    | inl j =>
      let x : Factor α := ⟨j,s⟩
      exact False.elim (existsPlain ⟨x,(plain_facts (x := x)).mp present,hy⟩)
    | inr j => exact pin_facts.mpr ((pin_facts (i := j) (s := s)).mp present)
  · rw [legal.1.2]; exact (covered rel _).mpr sub

private def single (f : Filing α) (x : Factor α) (hx : x ∈ f.scenario) : Case α where
  name := f.id
  facts := f.scenario
  ratio := [x]
  outcome := x.side
  ratio_nonempty := by simp
  ratio_polarity := by simp
  ratio_in_facts := by simpa [SubFactors] using hx

omit [DecidableEq α] in
private theorem pins_distinct (n : Nat) (s : Side) : (pads (α := α) n s).Nodup := by
  apply List.Pairwise.map _ _ (FiniteCapacity.distinct_range n)
  intro a b ne h
  exact ne (by simpa [pin] using h)

private theorem decode {n U G H f r} (a : Aligned (α := α) n U G H)
    (inside : f.scenario ⊆ U) (old : Anchored G f) (ok : Consistent G)
    (legal : LegalReplyBounded (n+1) H (filing n f) r) :
    ∃ c, Rep n c r ∧ LegalReplyBounded 1 G f c := by
  have clean := (consistency a).mpr ok
  have pins := pins_needed a inside clean legal.1
  obtain ⟨x,hx,inRatio⟩ := ordinary_needed a old clean legal.1
  let c := single f x hx
  have side : x.side = r.outcome := r.ratio_polarity _ inRatio
  let L := plain x :: pads n r.outcome
  have sub : L ⊆ r.ratio := List.cons_subset.mpr ⟨inRatio,pins⟩
  have nd : L.Nodup := List.nodup_cons.mpr ⟨plain_pads,pins_distinct ..⟩
  have perm := FiniteCapacity.saturated nd sub (by simpa [L,pads] using legal.2)
  have move : L.Perm (ruling n c).ratio := by
    change (plain x :: pads n r.outcome).Perm (pads n x.side ++ [plain x])
    rw [side]; exact List.perm_append_comm (l₁ := [plain x])
  have rel : Rep n c r := ⟨legal.1.1.1,legal.1.1.2,side.symm,perm.trans move⟩
  exact ⟨c,rel,⟨⟨rfl,rfl⟩,(consistency (extend a rel)).mp legal.1.2⟩,Nat.le_refl 1⟩

private theorem encode {n U G H f c} (a : Aligned (α := α) n U G H)
    (legal : LegalReplyBounded 1 G f c) :
    LegalReplyBounded (n+1) H (filing n f) (ruling n c) := by
  refine ⟨⟨⟨legal.1.1.1,congrArg (facts n) legal.1.1.2⟩,
    (consistency (extend a (canonical n c))).mpr legal.1.2⟩,?_⟩
  simpa [ruling,pads] using Nat.add_le_add_left legal.2 n

def pool (n : Nat) (P : List (Filing α)) := P.map (filing n)
def poolFactors (P : List (Filing α)) := P.flatMap Filing.scenario

private theorem game {n U G H} (a : Aligned (α := α) n U G H) (ok : Consistent G)
    (P : List (Filing α)) (inside : ∀ f ∈ P, f.scenario ⊆ U)
    (ready : ∀ f ∈ P, AdmissibleFiling f ∧ Anchored G f) (q s m) :
    Win (n+1) m (pool n P) H (facts n q) s ↔ Win 1 m P G q s := by
  induction m generalizing G H with
  | zero => exact forced a ok q s
  | succ m ih =>
    simp only [Win]
    apply or_congr (forced a ok q s)
    have next {f c r} (rel : Rep n c r) (h : LegalReplyBounded 1 G f c) :=
      ih (extend a rel) h.1.2 (fun f hf => ⟨(ready f hf).1,fun s => by
        obtain ⟨t,ht,o,sub⟩ := (ready f hf).2 s
        exact ⟨t,List.mem_cons_of_mem _ ht,o,sub⟩⟩)
    constructor
    · rintro ⟨F,hF,_,⟨r,legal⟩,all⟩
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hF
      obtain ⟨c,_,hc⟩ := decode a (inside _ hf) (ready _ hf).2 ok legal
      exact ⟨f,hf,(ready _ hf).1,⟨c,hc⟩,fun t ht =>
        (next (canonical n t) ht).mp (all _ (encode a ht))⟩
    · rintro ⟨f,hf,_,⟨c,hc⟩,all⟩
      refine ⟨filing n f,List.mem_map.mpr ⟨f,hf,rfl⟩,?_,⟨_,encode a hc⟩,?_⟩
      · intro side e
        have pinIn : pin 0 side ∈ (filing n f).scenario.forSide side :=
          List.mem_filter.mpr ⟨pin_facts.mpr (Nat.zero_le _),by simp [pin]⟩
        exact List.not_mem_nil (e ▸ pinIn)
      · intro r hr
        obtain ⟨t,rel,ht⟩ := decode a (inside _ hf) (ready _ hf).2 ok hr
        exact (next rel ht).mpr (all t ht)

theorem lift_game (n m : Nat) (P : List (Filing α)) (G : CaseBase α) (q s)
    (ok : Consistent G) (ready : ∀ f ∈ P, AdmissibleFiling f ∧ Anchored G f) :
    Win (n+1) m (pool n P) (docket n (poolFactors P) G) (facts n q) s ↔ Win 1 m P G q s :=
  game (initial ..) ok P (fun f hf _ hx => List.mem_flatMap.mpr ⟨f,hf,hx⟩) ready q s m

theorem ghost_lift (n : Nat) (U : Scenario α) {d : Case α} {G : CaseBase α}
    (ok : Consistent (d :: G)) : Consistent (ruling n d :: docket n U G) :=
  (consistency (extend (initial ..) (canonical n d))).mpr ok

theorem guard_count (n : Nat) (U : Scenario α) : (guards n U).length = 2*n := by
  unfold guards
  let chunk := fun i => [guardCase n U .plaintiff i,guardCase n U .defendant i]
  have eq (xs : List Nat) : (xs.flatMap chunk).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons a l ih => simp [chunk,List.flatMap_cons,Nat.mul_succ] at ih ⊢; omega
  simpa only [List.length_range] using eq (List.range n)

theorem inventory (n : Nat) (U : Scenario α) (G : CaseBase α)
    (thin : ∀ c ∈ G, c.ratio.length = 1) :
    (docket n U G).length = G.length + 2*n ∧ ∀ r ∈ docket n U G, r.ratio.length = n+1 := by
  refine ⟨by simp [docket,guard_count],?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h; simp [ruling,pads,thin _ hc]
  · obtain ⟨i,_,s,rfl⟩ := guard_mem.mp h; simp [guardCase,pads]

omit [DecidableEq α] in
theorem ratio_length (n : Nat) (c : Case α) :
    (ruling n c).ratio.length = n+c.ratio.length := by simp [ruling,pads]

def entries (P : List (Filing α)) (G : CaseBase α) :=
  (poolFactors P).length + (G.flatMap Case.facts).length + (G.flatMap Case.ratio).length

omit [DecidableEq α] in
private theorem fact_length (n : Nat) (X : Scenario α) :
    (facts n X).length = X.length + 2*(n+1) := by simp [facts,pads]; omega

private theorem sum_le {β γ : Type} (l : List β) (f : β → List γ) (b : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have x := h a List.mem_cons_self
    have y := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

private theorem part_le {β γ : Type} {x : β} {xs : List β} (h : x ∈ xs) (f : β → List γ) :
    (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|hi
    · omega
    · have := ih hi; omega

theorem lifted_size (n : Nat) (P : List (Filing α)) (G : CaseBase α)
    (thin : ∀ c ∈ G, c.ratio.length = 1) :
    entries (pool n P) (docket n (poolFactors P) G) ≤
      (P.length+G.length+2*n)*(entries P G+3*(n+1)) := by
  let U := poolFactors P
  let H := docket n U G
  let E := entries P G
  let k := n+1
  have u : U.length ≤ E := by simp only [U,E,entries]; omega
  have inv := inventory n U G thin
  have files : (pool n P).length = P.length := List.length_map _
  have fs (f) (hf : f ∈ pool n P) : f.scenario.length ≤ E+2*k := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have h : g.scenario.length ≤ U.length := part_le hg Filing.scenario
    change (facts n g.scenario).length ≤ E+2*k; rw [fact_length]; dsimp [k]; omega
  have cs (c) (hc : c ∈ H) : c.facts.length ≤ E+2*k := by
    rcases List.mem_append.mp hc with h|h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      have small := part_le hb Case.facts
      change (facts n b.facts).length ≤ E+2*k
      rw [fact_length]; unfold E entries k; omega
    · obtain ⟨i,_,s,rfl⟩ := guard_mem.mp h
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [fact_length]; dsimp [k]; omega)
  have p := sum_le (pool n P) Filing.scenario _ fs
  have c := sum_le H Case.facts _ cs
  have r := sum_le H Case.ratio k (fun x hx => Nat.le_of_eq (inv.2 x hx))
  change (poolFactors (pool n P)).length + (H.flatMap Case.facts).length +
    (H.flatMap Case.ratio).length ≤ _
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add p c) r)
  rw [files]
  change P.length*(E+2*k) + H.length*(E+2*k) + H.length*k ≤ _
  have size : H.length = G.length+2*n := inv.1
  rw [←Nat.add_mul,size]
  change (P.length+(G.length+2*n))*(E+2*k) + (G.length+2*n)*k ≤ (P.length+G.length+2*n)*(E+3*k)
  rw [←Nat.add_assoc,show E+3*k = E+2*k+k by omega,Nat.mul_add _ (E+2*k) k]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right k (show G.length+2*n ≤ P.length+G.length+2*n by omega)) _

/-- Complete classification of legal lists includes every ordering of the compulsory
    pins and singleton. In particular a duplicate consumes a slot and is excluded. -/
theorem legal_iff {n U G f} (inside : f.scenario ⊆ U) (old : Anchored (α := α) G f)
    (ok : Consistent G) (r : Case (Id α)) :
    LegalReplyBounded (n+1) (docket n U G) (filing n f) r ↔
      ∃ c, Rep n c r ∧ LegalReplyBounded 1 G f c := by
  refine ⟨decode (initial ..) inside old ok,?_⟩
  rintro ⟨c,rel,leg⟩
  refine ⟨⟨⟨rel.name.trans leg.1.1.1,rel.scenario.trans (congrArg (facts n) leg.1.1.2)⟩,
    (consistency (extend (initial ..) rel)).mpr leg.1.2⟩,?_⟩
  rw [rel.ratio.length_eq,ratio_length]
  exact Nat.add_le_add_left leg.2 _

theorem guarded_anchored {ι : Type} [DecidableEq ι] (M : ι → WidthOne.Menu α) (I : List ι)
    {i : ι} (hi : i ∈ I) : Anchored (WidthOne.guards M I) (WidthOne.filing M i) := by
  intro s; cases s with
  | plaintiff =>
    refine ⟨_,List.mem_flatMap.mpr ⟨i,hi,List.mem_cons_self⟩,rfl,?_⟩
    change SubFactors [_] (WidthOne.filing M i).scenario
    simp [SubFactors,WidthOne.filing]
  | defendant =>
    refine ⟨_,List.mem_flatMap.mpr ⟨i,hi,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,rfl,?_⟩
    change SubFactors [_] (WidthOne.filing M i).scenario
    simp [SubFactors,WidthOne.filing]

/-- On an unanchored empty source docket the global guards alone admit a pure-padding
    ratio, at every positive cap. Every source ruling cites at least one ordinary factor. -/
theorem unanchored_escape (n : Nat) (U : Scenario α) (f : Filing α) (s : Side) :
    ∃ r, LegalReplyBounded (n+1) (docket n U []) (filing n f) r ∧
      r.outcome = s ∧ r.ratio.length = n+1 ∧ ¬ ∃ c : Case α, Rep n c r := by
  let r : Case (Id α) := {
    name := f.id, facts := facts n f.scenario, outcome := s, ratio := pads (n+1) s
    ratio_nonempty := by simp [pads]
    ratio_in_facts := pads_facts (Nat.le_refl _)
    ratio_polarity := by intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl }
  have clean : Consistent (docket n U []) := (consistency (initial ..)).mpr (by
    intro bad; obtain ⟨_,h,_⟩ := (inconsistent_iff_pairwise_conflict _).mp bad; exact List.not_mem_nil h)
  have len : r.ratio.length = n+1 := by simp [r,pads]
  refine ⟨r,⟨⟨⟨rfl,rfl⟩,(WidthOne.cons_iff clean _).mpr ?_⟩,Nat.le_of_eq len⟩,rfl,len,?_⟩
  · intro g hg conflict
    have member : g ∈ guards n U := by simpa [docket] using hg
    obtain ⟨i,hi,t,rfl⟩ := guard_mem.mp member
    exact excluded (conflict.2.1 _ (pin_mem.mpr ⟨Nat.lt_trans hi (Nat.lt_succ_self _),conflict.1.symm⟩))
  · rintro ⟨c,rel⟩
    cases e : c.ratio with
    | nil => exact c.ratio_nonempty e
    | cons x xs =>
      have inside : plain x ∈ (ruling n c).ratio := List.mem_append_right _
        (List.mem_map.mpr ⟨x,by simp [e],rfl⟩)
      exact plain_pads (rel.ratio.mem_iff.mpr inside)

end PrecedentLean.WidthLift
