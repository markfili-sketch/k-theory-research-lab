//! The panel beside the picture: question, controls, reading. Italian and English.

use crate::app::{App, COUNT, GRID, MAX_START, Scene};
use crate::draw::sub;
use crate::{completion, semisimple};

/// An integer with a typographic minus.
pub fn signed(n: i64) -> String {
    if n < 0 { format!("−{}", -n) } else { n.to_string() }
}

fn stepper(id: &str, label: &str, value: i64, action: &str, can: (bool, bool)) -> String {
    let button = |sign: &str, shown: &str, on: bool| {
        format!(
            "<button id='{id}{}' data-act='{action}:{sign}' aria-label='{label} {shown}1' aria-disabled='{}'>{shown}</button>",
            if sign == "+" { "-up" } else { "-down" },
            !on
        )
    };
    format!(
        "<div class='step'><span>{label}</span>{}<output>{}</output>{}</div>",
        button("-", "−", can.0),
        signed(value),
        button("+", "+", can.1)
    )
}

fn choice(id: &str, action: &str, label: &str, on: bool) -> String {
    format!("<button id='{id}' class='choice' aria-pressed='{on}' data-act='{action}'>{label}</button>")
}

fn main_button(label: &str) -> String {
    format!("<button id='main' class='main' data-act='main'>{label}</button>")
}

pub fn panel(app: &App) -> String {
    match app.scene {
        Scene::Subtract => subtract(app),
        Scene::Blocks => blocks(app),
        Scene::Forward => forward(app),
    }
}

fn power(n: u32) -> String {
    format!("F<sup>{n}</sup>")
}

fn subtract(app: &App) -> String {
    let l = app.lang;
    let (a, b) = app.grid.pair;
    let class = signed(completion::class((a, b)));
    let top = i64::from(GRID);
    let (ai, bi) = (i64::from(a), i64::from(b));
    format!(
        "<h1>{title}</h1><p>{intro}</p>\
         <div class='reading'><strong class='c0'>{a} − {b} = {class}</strong><span>[{pa}] − [{pb}]</span></div>\
         {sa}{sb}{both}{main}<p>{after}</p><details id='more-1'><summary>{more}</summary><p>{note}</p></details>",
        title = l.pick("Come nasce la sottrazione", "Where subtraction comes from"),
        intro = l.pick(
            "Gli spazi vettoriali si sommano, ma non si sottraggono. Allora usiamo coppie: (a, b) vuol dire «a dimensioni meno b».",
            "Vector spaces can be added, not subtracted. So we use pairs: (a, b) means “a dimensions minus b”.",
        ),
        pa = power(a),
        pb = power(b),
        sa = stepper("a", "a", ai, "a", (ai > 0, ai < top)),
        sb = stepper("b", "b", bi, "b", (bi > 0, bi < top)),
        both = stepper_pair(app),
        main = main_button(if app.grid.folded {
            l.pick("Riapri la griglia", "Open the grid again")
        } else {
            l.pick("Fai scorrere le diagonali", "Slide along the diagonals")
        }),
        after = if app.grid.folded {
            l.pick(
                "Ogni diagonale è diventata un solo punto. I punti sono i numeri interi, negativi compresi: questo è K₀ di un campo.",
                "Each diagonal has become one point. The points are the integers, negatives included: this is K₀ of a field.",
            )
        } else {
            l.pick(
                "Aggiungere la stessa cosa da entrambe le parti non cambia la differenza: ti muovi lungo la diagonale colorata.",
                "Adding the same thing on both sides does not change the difference: you move along the coloured diagonal.",
            )
        },
        more = l.pick("In termini precisi", "In precise terms"),
        note = l.pick(
            "Per un campo F, due spazi di dimensione finita sono isomorfi se e solo se hanno la stessa dimensione, quindi le classi formano ℕ. Il completamento di Grothendieck di ℕ è ℤ, con [Fᵃ] − [Fᵇ] ↦ a − b (THM-001). In un monoide qualsiasi (a, b) ~ (c, d) quando a + d + k = c + b + k per qualche k; in ℕ il termine k si può togliere. La griglia mostra solo i valori da 0 a 7.",
            "Over a field F, two finite-dimensional spaces are isomorphic exactly when their dimensions agree, so the classes form ℕ. The Grothendieck completion of ℕ is ℤ, with [Fᵃ] − [Fᵇ] ↦ a − b (THM-001). In a general monoid (a, b) ~ (c, d) when a + d + k = c + b + k for some k; in ℕ the k can be dropped. The grid shows only the values 0 to 7.",
        ),
    )
}

fn stepper_pair(app: &App) -> String {
    let (a, b) = app.grid.pair;
    let label = app.lang.pick("entrambi", "both");
    stepper("both", label, 0, "both", (a.min(b) > 0, a.max(b) < GRID))
        .replace("<output>0</output>", "<output></output>")
}

fn ring_name(ring: &[usize]) -> String {
    let one = |&n: &usize| if n == 1 { "F".to_string() } else { format!("M{}(F)", sub(n)) };
    ring.iter().map(one).collect::<Vec<_>>().join(" × ")
}

fn blocks(app: &App) -> String {
    let l = app.lang;
    let b = &app.blocks;
    let regular = semisimple::regular_class(&b.ring);
    let coordinates = |c: &[i64]| {
        let inside = c.iter().map(|&x| signed(x)).collect::<Vec<_>>().join(", ");
        if c.len() == 1 { inside } else { format!("({inside})") }
    };
    let presets: String = [&[1][..], &[3], &[1, 2], &[1, 1, 1], &[2, 3, 1]]
        .iter()
        .map(|ring| {
            let sizes = ring.iter().map(ToString::to_string).collect::<Vec<_>>();
            choice(
                &format!("ring-{}", sizes.join("-")),
                &format!("ring:{}", sizes.join(":")),
                &ring_name(ring),
                b.ring == *ring,
            )
        })
        .collect();
    let steppers: String = (0..b.ring.len())
        .map(|i| {
            let c = b.class[i];
            let label = format!("{} {}", l.pick("colonne di", "columns of"), ring_name(&b.ring[i..=i]));
            stepper(&format!("count-{i}"), &label, c, &format!("count:{i}"), (c > *COUNT.start(), c < *COUNT.end()))
        })
        .collect();
    let groups = if b.ring.len() == 1 { "ℤ".to_string() } else { format!("ℤ<sup>{}</sup>", b.ring.len()) };
    let after = if !semisimple::is_module(&b.class) {
        l.pick(
            "Le colonne tratteggiate sono un debito. Nessun modulo ha questa classe, ma in K₀ esiste: è una differenza di moduli.",
            "Dashed columns are a debt. No module has this class, but it exists in K₀: it is a difference of modules.",
        )
    } else if b.class == regular {
        l.pick(
            "Questo è l’anello intero visto come modulo: tante colonne quanto è larga ogni matrice. Una colonna sola è il mattone, e vale 1.",
            "This is the whole ring seen as a module: as many columns as each matrix is wide. A single column is the brick, and counts 1.",
        )
    } else {
        l.pick(
            "K₀ conta i mattoni, un tipo alla volta. Non conta le caselle: una colonna alta vale 1 come una bassa.",
            "K₀ counts bricks, one kind at a time. It does not count cells: a tall column counts 1, like a short one.",
        )
    };
    format!(
        "<h1>{title}</h1><p>{intro}</p><div class='choices'>{presets}</div>\
         <div class='reading'><strong>{class}</strong><span>{dim} {d} · K₀ ≅ {groups}</span></div>\
         {steppers}{main}<p>{after}</p><details id='more-2'><summary>{more}</summary><p>{note}</p></details>",
        title = l.pick("Di quali mattoni è fatto", "What it is built from"),
        intro = l.pick(
            "Una matrice quadrata si taglia in colonne. Ogni colonna è un mattone che non si può dividere oltre.",
            "A square matrix can be cut into columns. Each column is a brick that cannot be divided further.",
        ),
        class = coordinates(&b.class),
        dim = l.pick("classe in K₀, dimensione", "class in K₀, dimension"),
        d = signed(semisimple::dimension(&b.ring, &b.class)),
        main = main_button(l.pick("Taglia l’anello in colonne", "Cut the ring into columns")),
        more = l.pick("In termini precisi", "In precise terms"),
        note = l.pick(
            "F è un campo e i moduli sono sinistri e finitamente generati. I moduli semplici di Mₙ(F) sono tutti isomorfi alla colonna Fⁿ, di dimensione n su F. Come modulo su sé stesso Mₙ(F) è la somma di n colonne: la sua classe è n, quella della colonna è 1 (THM-004, THM-007). In un prodotto di anelli ogni fattore ha la sua coordinata (THM-006). Per F × M₂(F) l’anello ha classe (1, 2).",
            "F is a field; modules are left and finitely generated. Every simple module of Mₙ(F) is isomorphic to the column Fⁿ, of dimension n over F. As a module over itself Mₙ(F) is the sum of n columns: its class is n, that of the column is 1 (THM-004, THM-007). In a product of rings each factor has its own coordinate (THM-006). For F × M₂(F) the ring has class (1, 2).",
        ),
    )
}

fn forward(app: &App) -> String {
    let l = app.lang;
    let net = &app.net;
    let trace = |x: [i64; 2]| {
        if net.is_a {
            let word = |n: i64| if n % 2 == 0 { l.pick("pari", "even") } else { l.pick("dispari", "odd") };
            format!("{}, {}", word(x[0]), word(x[1]))
        } else {
            ((x[0] + x[1]) % 4).to_string()
        }
    };
    let what = if net.is_a {
        l.pick("Copie al nodo 1 e al nodo 2: pari o dispari", "Copies at node 1 and at node 2: even or odd")
    } else {
        l.pick("Copie in tutto: resto diviso 4", "Copies in all: remainder on division by 4")
    };
    let starts = net.start;
    let presets: String = [
        ("starts:1:0:3:0", [[1, 0], [3, 0]], l.pick("1 copia o 3 copie", "1 copy or 3 copies")),
        ("starts:1:0:0:1", [[1, 0], [0, 1]], l.pick("nodo 1 o nodo 2", "node 1 or node 2")),
    ]
    .iter()
    .enumerate()
    .map(|(k, (action, value, label))| choice(&format!("starts-{k}"), action, label, starts == *value))
    .collect();
    let steppers: String = (0..2)
        .flat_map(|s| (0..2).map(move |i| (s, i)))
        .map(|(s, i)| {
            let n = starts[s][i];
            let label = format!("{} {}, {} {}", l.pick("storia", "story"), s + 1, l.pick("nodo", "node"), i + 1);
            let can = (n > 0 && starts[s][0] + starts[s][1] > 1, n < MAX_START);
            stepper(&format!("start-{s}-{i}"), &label, n, &format!("start:{s}:{i}"), can)
        })
        .collect();
    let met = net.now[0] == net.now[1];
    let (tone, verdict) = if net.asked && !net.same_class() {
        (
            "no",
            l.pick(
                "Mai, in qualunque ordine si inoltri. Le due tracce sono diverse e inoltrare non le cambia.",
                "Never, in whatever order copies are forwarded. The two traces differ and forwarding cannot change them.",
            ),
        )
    } else if net.asked && net.busy() {
        ("", l.pick("Le tracce coincidono, quindi si può. Guarda come.", "The traces agree, so they can. Watch how."))
    } else if met {
        (
            "yes",
            l.pick(
                "Le due storie sono arrivate alla stessa situazione.",
                "The two stories have reached the same situation.",
            ),
        )
    } else {
        (
            "",
            l.pick(
                "Tocca un nodo per inoltrare una copia: la copia sparisce e ne partono tante quante dicono le frecce.",
                "Tap a node to forward one copy: that copy disappears and as many leave as the arrows say.",
            ),
        )
    };
    format!(
        "<h1>{title}</h1><p>{intro}</p><div class='choices'>{na}{nb}</div><div class='choices'>{presets}</div>\
         <div class='reading'><span>{what}</span><div class='traces'><b class='c0'>{t0}</b><b class='c1'>{t1}</b></div></div>\
         <p class='verdict {tone}' role='status'>{verdict}</p>{main}\
         <button id='restart' class='plain' data-act='restart'>{restart}</button>\
         <details id='starts'><summary>{change}</summary>{steppers}</details>\
         <details id='more-3'><summary>{more}</summary><p>{note}</p></details>",
        title = l.pick("Due storie possono incontrarsi?", "Can two stories meet?"),
        intro = l.pick(
            "Stessa rete, due partenze diverse. Inoltrando copie si può arrivare alla stessa identica situazione?",
            "Same network, two different starts. By forwarding copies, can they reach exactly the same situation?",
        ),
        na = choice("net-a", "network:a", l.pick("Rete A", "Network A"), net.is_a),
        nb = choice("net-b", "network:b", l.pick("Rete B", "Network B"), !net.is_a),
        t0 = trace(net.now[0]),
        t1 = trace(net.now[1]),
        main = main_button(l.pick("Possono incontrarsi?", "Can they meet?")),
        restart = l.pick("Ricomincia", "Start again"),
        change = l.pick("Cambia le partenze", "Change the starts"),
        more = l.pick("In termini precisi, e i limiti", "In precise terms, and the limits"),
        note = l.pick(
            "Le due reti hanno lo stesso polinomio caratteristico, x² − 4x − 1, ma gruppi diversi: (ℤ/2)² per A e ℤ/4 per B. Due situazioni non nulle possono raggiungerne una comune se e solo se hanno la stessa classe in questo gruppo, che è K₀ dell’algebra di Leavitt della rete (THM-024; risultato noto). Vale per copie esatte, contate una per una, come in un registro. Non dice nulla su persone informate o convinte: se due copie contano come una, il gruppo diventa nullo.",
            "The two networks have the same characteristic polynomial, x² − 4x − 1, but different groups: (ℤ/2)² for A and ℤ/4 for B. Two nonzero situations can reach a common one exactly when they have the same class in this group, which is K₀ of the Leavitt path algebra of the network (THM-024; a known result). This holds for exact copies, counted one by one, as in a log. It says nothing about people who are informed or convinced: if two copies count as one, the group becomes zero.",
        ),
    )
}
