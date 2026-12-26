//! Charts as standalone SVG files, in English and Italian, for light and dark pages.

use std::fmt::Write;

/// A text in English and in Italian.
pub type Two = [&'static str; 2];

pub const WIDTH: f64 = 720.0;
const STYLE: &str = "<style>\
.k0{--k-bg:#fff;--k-ink:#1b1f3b;--k-soft:#555a78;--k-line:#d5d8e6;--k-one:#009096;--k-two:#c2571a;\
font-family:Inter,system-ui,sans-serif;font-size:14px}\
@media(prefers-color-scheme:dark){.k0{--k-bg:#14162b;--k-ink:#eceef7;--k-soft:#aeb3cd;--k-line:#3b4068;--k-one:#12a5a8;--k-two:#e0783a}}\
.k0 text{fill:var(--k-soft)}.k0 .b{fill:var(--k-ink);font-weight:600}.k0 .one{fill:var(--k-one)}.k0 .two{fill:var(--k-two)}\
.k0 .grid{stroke:var(--k-line);stroke-width:1}.k0 .ref{stroke:var(--k-soft);stroke-width:1.5;stroke-dasharray:6 4}\
.k0 .line{fill:none;stroke:var(--k-one);stroke-width:2;stroke-linejoin:round;stroke-linecap:round}\
.k0 .dot{fill:var(--k-one);stroke:var(--k-bg);stroke-width:2}.k0 .hit{fill:transparent}.k0 .ring{fill:var(--k-bg);stroke:var(--k-line);stroke-width:1}\
.k0 .mark{stroke:var(--k-two);stroke-width:3}</style>";

pub struct Svg {
    height: f64,
    title: String,
    body: String,
}

impl Svg {
    /// `title` states the finding, `note` says what is drawn.
    pub fn new(height: f64, title: &str, note: &str) -> Self {
        let mut svg = Self { height, title: format!("{title}. {note}"), body: String::new() };
        svg.text(0.0, 18.0, "start", "b", title);
        svg.text(0.0, 40.0, "start", "", note);
        svg
    }

    pub fn text(&mut self, x: f64, y: f64, anchor: &str, class: &str, text: &str) {
        write!(self.body, "<text x=\"{x:.1}\" y=\"{y:.1}\" text-anchor=\"{anchor}\"").unwrap();
        if !class.is_empty() {
            write!(self.body, " class=\"{class}\"").unwrap();
        }
        writeln!(self.body, ">{}</text>", escape(text)).unwrap();
    }

    pub fn line(&mut self, class: &str, from: (f64, f64), to: (f64, f64)) {
        writeln!(
            self.body,
            "<line class=\"{class}\" x1=\"{:.1}\" y1=\"{:.1}\" x2=\"{:.1}\" y2=\"{:.1}\"/>",
            from.0, from.1, to.0, to.1
        )
        .unwrap();
    }

    /// A column standing on `base`, rounded at the top.
    pub fn column(&mut self, class: &str, x: f64, base: f64, width: f64, height: f64, tip: &str) {
        let r = height.min(4.0);
        writeln!(
            self.body,
            "<path class=\"{class}\" d=\"M{x:.1} {base:.1}v{:.1}q0 {:.1} {r:.1} {:.1}h{:.1}q{r:.1} 0 {r:.1} {r:.1}v{:.1}z\"><title>{}</title></path>",
            r - height, -r, -r, width - 2.0 * r, height - r, escape(tip)
        )
        .unwrap();
    }

    pub fn circle(&mut self, class: &str, x: f64, y: f64, r: f64, tip: &str) {
        writeln!(
            self.body,
            "<circle class=\"{class}\" cx=\"{x:.1}\" cy=\"{y:.1}\" r=\"{r:.1}\"><title>{}</title></circle>",
            escape(tip)
        )
        .unwrap();
    }

    pub fn path(&mut self, points: &[(f64, f64)]) {
        let d: Vec<_> = points.iter().map(|(x, y)| format!("{x:.1} {y:.1}")).collect();
        writeln!(self.body, "<path class=\"line\" d=\"M{}\"/>", d.join("L")).unwrap();
    }

    pub fn finish(self) -> String {
        let title = escape(&self.title);
        format!(
            "<svg xmlns=\"http://www.w3.org/2000/svg\" class=\"k0\" viewBox=\"-20 -12 {} {}\" role=\"img\" aria-label=\"{title}\" \
             style=\"background:var(--k-bg)\">\n{STYLE}\n{}</svg>\n",
            WIDTH + 40.0,
            self.height + 16.0,
            self.body
        )
    }
}

fn escape(text: &str) -> String {
    text.replace('&', "&amp;").replace('<', "&lt;").replace('"', "&quot;")
}

/// Decimal comma in Italian.
pub fn number(lang: usize, value: f64, digits: usize) -> String {
    let text = format!("{value:.digits$}");
    if lang == 1 { text.replace('.', ",") } else { text }
}

/// Thousands separated: comma in English, point in Italian.
pub fn whole(lang: usize, value: usize) -> String {
    let digits = value.to_string();
    let mut out = String::new();
    for (k, c) in digits.chars().enumerate() {
        if k > 0 && (digits.len() - k) % 3 == 0 {
            out.push([',', '.'][lang]);
        }
        out.push(c);
    }
    out
}

/// One line of measured values on a plot with a reference value.
pub struct Curve<'a> {
    pub title: String,
    pub note: &'a str,
    pub x_name: &'a str,
    /// (position on the axis, label)
    pub x_ticks: Vec<(f64, String)>,
    /// (value, label)
    pub y_ticks: Vec<(f64, String)>,
    pub points: Vec<(f64, f64, String)>,
    pub reference: Option<(f64, String)>,
    pub last: String,
}

pub fn curve(c: &Curve) -> String {
    const H: f64 = 380.0;
    let (left, right, top, bottom) = (52.0, WIDTH - 24.0, 84.0, H - 56.0);
    let mut svg = Svg::new(H, &c.title, c.note);
    let span = |v: &[(f64, String)]| (v[0].0, v[v.len() - 1].0);
    let ((x0, x1), (y0, y1)) = (span(&c.x_ticks), span(&c.y_ticks));
    let x = |v: f64| left + (v - x0) / (x1 - x0) * (right - left);
    let y = |v: f64| bottom - (v - y0) / (y1 - y0) * (bottom - top);
    for (v, label) in &c.y_ticks {
        svg.line("grid", (left, y(*v)), (right, y(*v)));
        svg.text(left - 10.0, y(*v) + 5.0, "end", "", label);
    }
    for (v, label) in &c.x_ticks {
        // A long last label ends where the picture ends.
        let (at, anchor) = if *v == x1 && label.len() > 5 { (right + 20.0, "end") } else { (x(*v), "middle") };
        svg.text(at, bottom + 22.0, anchor, "", label);
    }
    svg.text((left + right) / 2.0, bottom + 46.0, "middle", "", c.x_name);
    if let Some((v, label)) = &c.reference {
        svg.line("ref", (left, y(*v)), (right, y(*v)));
        svg.text(left + 6.0, y(*v) + 20.0, "start", "", label);
    }
    let points: Vec<_> = c.points.iter().map(|p| (x(p.0), y(p.1))).collect();
    svg.path(&points);
    for (point, value) in points.iter().zip(&c.points) {
        svg.circle("hit", point.0, point.1, 8.0, &value.2);
    }
    if let Some(end) = points.last() {
        svg.circle("dot", end.0, end.1, 5.0, &c.last);
        svg.text(right, end.1 + 26.0, "end", "b", &c.last);
    }
    svg.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_in_two_languages() {
        assert_eq!(whole(0, 1_234_567), "1,234,567");
        assert_eq!(whole(1, 999), "999");
        assert_eq!(number(1, 0.374, 2), "0,37");
    }
}
